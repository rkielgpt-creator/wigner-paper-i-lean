module
public import OpposingRetainedPhysical
public import OpposingUnequalAccumulation

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Wigner.PaperOneTrapasso
open scoped SchwartzMap

/-- Physical energy-plane version of the signed-root ratio mask. -/
def retainedRatioPanel (E₀ ρ : ℝ) (left : Bool) (ε E₁ C₁ C₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedEnergyShell E₀ E₁ C₁ C₀ p * (if left then retainedEnergyRatio ρ ε p.1 p.2
    else retainedEnergyRatio ρ ε p.2 p.1)

theorem retainedRatioPanel_continuous (E₀ ρ : ℝ) (left : Bool) (ε E₁ C₁ C₀ : ℝ) :
    Continuous (retainedRatioPanel E₀ ρ left ε E₁ C₁ C₀) := by
  have hs := (retainedEnergy_smooth E₀ E₁ C₁ C₀ ρ ε).1.continuous
  unfold retainedRatioPanel
  apply hs.mul
  cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true,retainedEnergyRatio] <;>
    exact Real.smoothTransition.continuous.comp (by fun_prop)

theorem retainedRatioPanel_root {e : ℝ} (a : UnequalGeometry e) (left : Bool)
    (ε E₁ C₁ C₀ : ℝ) :
    retainedEnergyRoot (retainedRatioPanel a.E a.ρ left ε E₁ C₁ C₀) =
      a.shellRatio left ε E₁ C₁ C₀ := by
  funext p
  simp only [retainedEnergyRoot,retainedRatioPanel,UnequalGeometry.shellRatio,
    separatedRootBranchCutoffDot,one_mul]
  rfl

/-- Exact original mode-pair partition, before the signed time
substitution. The terms use the same angular index and the same
spatial units of Rq² throughout. -/
theorem retained_original_partition {e : ℝ} (a : UnequalGeometry e)
    (j ℓ : ℕ) (E₁ C₁ C₀ ε : ℝ) {q R η l : ℝ} (u : ℝ)
    (he : 0 < e) (hq : 0 < q) (hR : 0 < R) (hη : 0 < η)
    (hl : 0 < l) (hs : η*a.G ≤ q*l/4)
    {χTube ζ χz χg : ℝ → ℝ} (hTube : Continuous χTube) (hζ : Continuous ζ)
    (hz : Continuous χz) (hg : Continuous χg) (hgs : ∀ g, a.G < |g| → χg g = 0)
    {f v : ℝ → ℂ} (hf : Continuous f) (hv : Continuous v) :
    let J := fun E => retainedOriginalModePair e a.L j ℓ χTube ζ χz χg E R q η l u a.W f v
    J (fun _ => 1) =
      J (fun p => 1-retainedEnergyShell a.E E₁ C₁ C₀ p) +
      J (retainedRatioPanel a.E a.ρ true ε E₁ C₁ C₀) +
      J (retainedRatioPanel a.E a.ρ false ε E₁ C₁ C₀) +
      J (retainedEnergyMiddle a.E E₁ C₁ C₀ a.ρ ε) := by
  intro J
  have hJ (E : ℝ × ℝ → ℝ) (hE : Continuous E) :
      J E = (Real.pi:ℂ) * retainedEnergyPanelPair e a.L j χTube ζ χz χg E
        q R η (↑(ℓ+1:ℕ)) a.G l u a.W f v :=
    retained_original_mode_pair_eq j ℓ he hq hR hη hl hs hTube hζ hz hg hgs hE hf hv
  obtain ⟨hS,hM⟩ := retainedEnergy_smooth a.E E₁ C₁ C₀ a.ρ ε
  rw [hJ _ continuous_const,hJ (fun p => 1-retainedEnergyShell a.E E₁ C₁ C₀ p) (continuous_const.sub hS.continuous),
    hJ _ (retainedRatioPanel_continuous _ _ true _ _ _ _),
    hJ _ (retainedRatioPanel_continuous _ _ false _ _ _ _),hJ _ hM.continuous,
    ← mul_add,← mul_add,← mul_add]
  congr 1
  rw [retainedEnergy_panel_pair_eq,
    retainedEnergy_panel_pair_eq _ _ _ _ _ _ _ (retainedRatioPanel _ _ true _ _ _ _),
    retainedEnergy_panel_pair_eq _ _ _ _ _ _ _ (retainedRatioPanel _ _ false _ _ _ _),
    retainedRatioPanel_root a,retainedRatioPanel_root a]
  exact retainedEnergy_band_partition a j E₁ C₁ C₀ ε _ u he hq hR hη hl hs hTube hζ hz hg hf hv

/-- The operators from the dyadic norm-sum theorem realize the
literal original τ,t mode pair on both branches. -/
theorem unequal_realization_original {e : ℝ} (a : UnequalGeometry e) (j ℓ : ℕ)
    (left : Bool) (ε E₁ C₁ C₀ : ℝ) {q R η l u : ℝ}
    (he : 0 < e) (hq : 0 < q) (hR : 0 < R) (hη : 0 < η)
    (hl : 0 < l) (hs : η*a.G ≤ q*l/4)
    {χTube ζ χz χg : ℝ → ℝ} (hTube : Continuous χTube) (hζ : Continuous ζ)
    (hz : Continuous χz) (hg : Continuous χg) (hgs : ∀ g, a.G < |g| → χg g = 0)
    {T : PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot}
    (hT : UnequalRealization e a.L j χTube ζ χz χg (a.shellRatio left ε E₁ C₁ C₀)
      q R η (↑(ℓ+1:ℕ)) a.G l u a.W T)
    (f v : 𝓢(ℝ,ℂ)) (hf : HasCompactSupport (f : ℝ → ℂ)) (hv : HasCompactSupport (v : ℝ → ℂ)) :
    inner ℂ (v.toLp 2 volume) (T (f.toLp 2 volume)) =
      retainedOriginalModePair e a.L j ℓ χTube ζ χz χg
        (retainedRatioPanel a.E a.ρ left ε E₁ C₁ C₀) R q η l u a.W
        (separatedConjugateSchwartzDot v hv) f := by
  rw [retained_original_mode_pair_eq j ℓ he hq hR hη hl hs hTube hζ hz hg hgs
    (retainedRatioPanel_continuous _ _ _ _ _ _ _) (separatedConjugateSchwartzDot v hv).continuous
    f.continuous,retainedEnergy_panel_pair_eq,retainedRatioPanel_root a]
  exact hT f v hf hv

#print axioms retainedRatioPanel_continuous
#print axioms retainedRatioPanel_root
#print axioms retained_original_partition
#print axioms unequal_realization_original
end Wigner.Opposing.Tube
