module
public import OpposingEnergyIntegral

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory

/-- Physical band pairing with an energy-plane multiplier. -/
def retainedEnergyPanelPair (e L : ℝ) (j : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (q R η n G l u W : ℝ) (f v : ℝ → ℂ) : ℂ :=
  ∫ θ in Icc (0:ℝ) (2*Real.pi), ∫ g in Ioc (-G) G,
    ∫ w, (E w.2 : ℂ) * separatedOriginalPhysicalIntegrandDot e L j χTube ζ χz χg
      (fun _ => 1) q R η n f v θ g w ∂separatedFiniteEnergyMeasureDot l u W

def retainedEnergyRoot (E : ℝ × ℝ → ℝ) (p : SeparatedAmplitudeChartDot) : ℝ :=
  E ((p 8)^2,(p 9)^2)

private theorem retainedEnergy_factor (e L : ℝ) (j : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (χ : SeparatedAmplitudeChartDot → ℝ) (q R η n : ℝ)
    (f v : ℝ → ℂ) (x : RetainedBandPoint) :
    retainedBandValue e L j χTube ζ χz χg χ q R η n f v x =
      (χ (separatedPhysicalEnergyPointDot q R η ((1/R)/η) x.2.1 x.1 x.2.2) : ℂ) *
        retainedBandValue e L j χTube ζ χz χg (fun _ => 1) q R η n f v x := by
  dsimp only [retainedBandValue,separatedOriginalPhysicalIntegrandDot,separatedOriginalPhysicalCutoffDot]
  push_cast
  ring

theorem retainedEnergy_panel_pair_eq (e L : ℝ) (j : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (q R η n G l u W : ℝ) (f v : ℝ → ℂ) :
    retainedEnergyPanelPair e L j χTube ζ χz χg E q R η n G l u W f v =
    separatedOriginalPhysicalBandPairDot e L j χTube ζ χz χg (retainedEnergyRoot E)
      q R η n G l u W f v := by
  unfold retainedEnergyPanelPair separatedOriginalPhysicalBandPairDot
  apply integral_congr_ae
  filter_upwards with θ
  apply integral_congr_ae
  filter_upwards with g
  apply integral_congr_ae
  filter_upwards [separatedFiniteEnergyBox_ae_dot l u W] with w hw
  have hf := retainedEnergy_factor e L j χTube ζ χz χg (retainedEnergyRoot E)
    q R η n f v (θ,g,w)
  have hroot : retainedEnergyRoot E (separatedPhysicalEnergyPointDot q R η ((1/R)/η) g θ w) =
      E w.2 := by
    change E ((Real.sqrt w.2.1)^2,(Real.sqrt w.2.2)^2) = E w.2
    rw [Real.sq_sqrt hw.2.1.1,Real.sq_sqrt hw.2.2.1]
  dsimp only at hf
  rw [hroot] at hf
  exact hf.symm

/-- Exact decomposition of the iterated physical band integral.
The exterior and middle terms have genuine (U,V) multipliers; the
unequal terms are the same original pairs as in the norm estimates. -/
theorem retainedEnergy_band_partition {e : ℝ} (a : UnequalGeometry e)
    (j : ℕ) (E₁ C₁ C₀ ε n : ℝ) {q R η l : ℝ} (u : ℝ)
    (he : 0 < e) (hq : 0 < q) (hR : 0 < R) (hη : 0 < η)
    (hl : 0 < l) (hsmall : η*a.G ≤ q*l/4)
    {χTube ζ χz χg : ℝ → ℝ} (hTube : Continuous χTube) (hζ : Continuous ζ)
    (hz : Continuous χz) (hg : Continuous χg)
    {f v : ℝ → ℂ} (hf : Continuous f) (hv : Continuous v) :
    let J := fun χ => separatedOriginalPhysicalBandPairDot e a.L j χTube ζ χz χg χ
      q R η n a.G l u a.W f v
    let K := fun E => retainedEnergyPanelPair e a.L j χTube ζ χz χg E
      q R η n a.G l u a.W f v
    J (fun _ => 1) =
      K (fun p => 1-retainedEnergyShell a.E E₁ C₁ C₀ p) +
      J (a.shellRatio true ε E₁ C₁ C₀) + J (a.shellRatio false ε E₁ C₁ C₀) +
      K (retainedEnergyMiddle a.E E₁ C₁ C₀ a.ρ ε) := by
  intro J K
  let F (χ : SeparatedAmplitudeChartDot → ℝ) :=
    retainedBandValue e a.L j χTube ζ χz χg χ q R η n f v
  let μ := retainedBandMeasure a.G l u a.W
  let X := retainedEnergyRoot (fun p => 1-retainedEnergyShell a.E E₁ C₁ C₀ p)
  let M := retainedEnergyRoot (retainedEnergyMiddle a.E E₁ C₁ C₀ a.ρ ε)
  let A := a.shellRatio true ε E₁ C₁ C₀
  let B := a.shellRatio false ε E₁ C₁ C₀
  have hI (χ : SeparatedAmplitudeChartDot → ℝ) (hχ : Continuous χ) : Integrable (F χ) μ :=
    retainedBand_integrable j n he hq hR hη hl hsmall hTube hζ hz hg hχ hf hv
  have hJ (χ : SeparatedAmplitudeChartDot → ℝ) (hi : Integrable (F χ) μ) :
      J χ = ∫ x, F χ x ∂μ := retainedBand_pair_eq hi
  have hXY : Continuous (fun p : SeparatedAmplitudeChartDot => ((p 8)^2,(p 9)^2)) := by fun_prop
  obtain ⟨hS,hM⟩ := retainedEnergy_smooth a.E E₁ C₁ C₀ a.ρ ε
  have hX' := hI X ((continuous_const.sub hS.continuous).comp hXY)
  have hM' := hI M (hM.continuous.comp hXY)
  have hA' := hI A (separatedRootBranchCutoff_smooth_dot true a.ρ ε a.E E₁ C₁ C₀
    (χparam:=fun _ => 1) contDiff_const).continuous
  have hB' := hI B (separatedRootBranchCutoff_smooth_dot false a.ρ ε a.E E₁ C₁ C₀
    (χparam:=fun _ => 1) contDiff_const).continuous
  have hK (E : ℝ × ℝ → ℝ) : K E = J (retainedEnergyRoot E) :=
    retainedEnergy_panel_pair_eq _ _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _
  rw [hK,hK]
  change J (fun _ => 1) = J X + J A + J B + J M
  rw [hJ _ (hI _ continuous_const),hJ _ hX',hJ _ hA',hJ _ hB',hJ _ hM',
    ← integral_add' hX' hA',← integral_add' (hX'.add hA') hB',
    ← integral_add' ((hX'.add hA').add hB') hM']
  apply integral_congr_ae
  filter_upwards with x
  let p := separatedPhysicalEnergyPointDot q R η ((1/R)/η) x.2.1 x.1 x.2.2
  have hF (χ : SeparatedAmplitudeChartDot → ℝ) :
      F χ x = (χ p : ℂ)*F (fun _ => 1) x := retainedEnergy_factor _ _ _ _ _ _ _ χ _ _ _ _ _ _ _
  have hpart : X p + A p + B p + M p = 1 := retainedEnergy_partition a E₁ C₁ C₀ ε p
  change F (fun _ => 1) x = F X x + F A x + F B x + F M x
  rw [hF X,hF A,hF B,hF M,← add_mul,← add_mul,← add_mul,← Complex.ofReal_add,
    ← Complex.ofReal_add,← Complex.ofReal_add,hpart,Complex.ofReal_one,one_mul]

#print axioms retainedEnergy_panel_pair_eq
#print axioms retainedEnergy_band_partition
end Wigner.Opposing.Tube
