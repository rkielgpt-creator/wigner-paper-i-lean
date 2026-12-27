module
public import OpposingEnergyPartition

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set Real
open scoped ContDiff

/-- A positive panel and ratio width can be fixed using only the
energy geometry. Every smaller positive smoothing width is allowed. -/
theorem retainedEnergy_panel_exists {E₀ C₀ ρ : ℝ}
    (hE : 0 < E₀) (hC : E₀ < C₀) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ ε₀ a b : ℝ, 0 < ε₀ ∧ 0 < a ∧ a < b ∧ C₀ < b ∧
      ∀ ε E₁ C₁ : ℝ, 0 < ε → ε ≤ ε₀ → E₀ < E₁ → C₁ < C₀ →
      ContDiff ℝ ∞ (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) ∧
      tsupport (retainedEnergyMiddle E₀ E₁ C₁ C₀ ρ ε) ⊆ Ioo a b ×ˢ Ioo a b := by
  let r := ρ/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < ρ := by unfold r; linarith
  have hsq : 0 < ρ^2-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (add_pos hρ hr)]
  let f := retainedEnergyFloor E₀ r
  have hf : 0 < f := by unfold f retainedEnergyFloor; positivity
  have hC₀ := hE.trans hC
  refine ⟨(ρ^2-r^2)*E₀/(1+r^2),f/2,C₀+f,by positivity,by positivity,
    by linarith,by linarith,?_⟩
  intro ε E₁ C₁ hε hε' hE' hC'
  have hlo : f/2 < retainedEnergyFloor E₀ r := by change f/2 < f; linarith
  exact retainedEnergy_panel hE hE' hC' hr hr'.le hρ' hε hε' hlo hlo
    (by linarith) (by linarith)

/-- The product of the z and g cutoffs is an admissible signed chart
mask in the two-variable fixed-harmonic estimate. -/
theorem retainedEnergy_chart_mask {l u g₀ G₀ : ℝ} {χz χg : ℝ → ℝ}
    (hz : ContDiff ℝ ∞ χz) (hg : ContDiff ℝ ∞ χg)
    (hzs : tsupport χz ⊆ Icc l u)
    (hgs : ∀ g, χg g ≠ 0 → g₀ ≤ |g| ∧ |g| ≤ G₀) :
    let D := fun p : ℝ × ℝ => χz p.1 * χg p.2
    ContDiff ℝ ∞ D ∧ tsupport D ⊆ Icc l u ×ˢ univ ∧
      tsupport D ⊆ Icc l u ×ˢ {g : ℝ | g₀ ≤ |g| ∧ |g| ≤ G₀} := by
  intro D
  have hs : tsupport D ⊆ Icc l u ×ˢ {g : ℝ | g₀ ≤ |g| ∧ |g| ≤ G₀} := by
    refine closure_minimal ?_ (isClosed_Icc.prod
      ((isClosed_le continuous_const continuous_id.abs).inter
        (isClosed_le continuous_id.abs continuous_const)))
    intro p hp
    change χz p.1 * χg p.2 ≠ 0 at hp
    exact ⟨hzs (subset_closure (left_ne_zero_of_mul hp)),hgs _ (right_ne_zero_of_mul hp)⟩
  exact ⟨(hz.comp contDiff_fst).mul (hg.comp contDiff_snd),
    fun p hp => ⟨(hs hp).1,mem_univ _⟩,hs⟩

/-- Pointwise partition of the original physical band integrand at
positive or zero energies. This includes the temporal phase exactly
as it occurs in the original scalar. -/
theorem retainedEnergy_integrand_partition {e : ℝ} (a : UnequalGeometry e)
    (j : ℕ) (χTube ζ χz χg : ℝ → ℝ) (E₁ C₁ C₀ ε q R η n : ℝ)
    (f v : ℝ → ℂ) (θ g : ℝ) (w : ℝ × ℝ × ℝ) (hU : 0 ≤ w.2.1) (hV : 0 ≤ w.2.2) :
    let T := fun (χ : SeparatedAmplitudeChartDot → ℝ) =>
      separatedOriginalPhysicalIntegrandDot e a.L j χTube ζ χz χg χ q R η n f v θ g w
    ((1-retainedEnergyShell a.E E₁ C₁ C₀ w.2 : ℝ):ℂ) * T (fun _ => 1) +
      T (a.shellRatio true ε E₁ C₁ C₀) + T (a.shellRatio false ε E₁ C₁ C₀) +
      (retainedEnergyMiddle a.E E₁ C₁ C₀ a.ρ ε w.2 : ℂ) * T (fun _ => 1) =
      T (fun _ => 1) := by
  intro T
  let p := separatedPhysicalEnergyPointDot q R η ((1/R)/η) g θ w
  have hT (χ : SeparatedAmplitudeChartDot → ℝ) :
      T χ = (χ p : ℂ) * T (fun _ => 1) := by
    dsimp only [T,p,separatedOriginalPhysicalIntegrandDot,separatedOriginalPhysicalCutoffDot]
    push_cast
    ring
  have he : ((p 8)^2,(p 9)^2) = w.2 := by
    change ((Real.sqrt w.2.1)^2,(Real.sqrt w.2.2)^2) = w.2
    rw [Real.sq_sqrt hU,Real.sq_sqrt hV]
  have h := retainedEnergy_partition a E₁ C₁ C₀ ε p
  dsimp only at h
  rw [he] at h
  rw [hT (a.shellRatio true ε E₁ C₁ C₀),hT (a.shellRatio false ε E₁ C₁ C₀),
    ← add_mul,← add_mul,← add_mul,← Complex.ofReal_add,← Complex.ofReal_add,← Complex.ofReal_add,
    h,Complex.ofReal_one,one_mul]

#print axioms retainedEnergy_panel_exists
#print axioms retainedEnergy_chart_mask
#print axioms retainedEnergy_integrand_partition
end Wigner.Opposing.Tube
