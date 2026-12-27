module
public import OpposingOffRadial

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d r : ℝ}

theorem nearLeft_pos (e : ℝ) : 0 < nearLeft (shearB e) := by
  have := zero_lt_one.trans_le (shear_pos e)
  unfold nearLeft
  positivity

theorem nearRight_pos (e : ℝ) : 0 < nearRight (shearB e) := by
  have := zero_lt_one.trans_le (shear_pos e)
  unfold nearRight
  positivity

/-- A uniform off-frequency estimate in the original input energy. The
constants are independent of the degree and both dyadic indices. -/
theorem off_uniform (hp : Panel a b c d r) (e : ℝ) :
    ∃ ε τ : ℝ, 0 < ε ∧ 0 < τ ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
    (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, 2*(f i).eta ≤ τ*(f i).rho →
    ∀ (m k : ℤ), (f i).q = dyadic m → ∀ n,
      OffBandFourier e j χ (H i) n (f i) (nearLeft (shearB e)) (nearRight (shearB e)) m k C := by
  have hβ := zero_lt_one.trans_le (shear_pos e)
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  obtain ⟨v,hv,hw⟩ := slope_window hβ
  let ε := min (v/2) (min (δ/2) (1/(8*shearB e)))
  have he : 0 < ε := lt_min (half_pos hv) (lt_min (half_pos hb.radius) (by positivity))
  have hd : 2*ε ≤ δ := by
    have h : ε ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hs : ε ≤ 1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)
  have hw' : disk (2*ε) ⊆ disk v :=
    Metric.closedBall_subset_closedBall (by linarith [show ε ≤ v/2 from min_le_left _ _])
  have ha := hp.margin.trans hp.left
  have hd' := (hp.margin.trans hp.right).trans_le hp.output
  have ht : 0 < smallRatio (shearB e) a d :=
    lt_min one_pos (by positivity)
  refine ⟨ε,_,he,ht,?_⟩
  intro ι f H j L χ hf hh hχ
  let F (i : ι × ℝ) := withAngle (f i.1) i.2
  have hf' (i : ι × ℝ) : Shell ε L (F i) := (hf i.1).angle _
  obtain ⟨C,hC,h⟩ := fixed_decay hp hb hd hs (fun p h => hw p (hw' h))
    hf' j hχ (hh.reindex Prod.fst) 3
  refine ⟨6*‖sphericalConstant‖*C,by positivity,?_⟩
  intro i hη m k hq n U ξ hξ
  apply le_trans _ (radial_cost hC (hf i).q (hf i).rho (zero_lt_one.trans_le (hf i).R) ξ)
  apply radial_shell hp hb hd hs (hf i) j n hχ (hh.chartMask i) U ξ
  exact fun θ z hz g => h (i,θ) hη m k hq ξ hξ z hz U g

#check off_uniform
#print axioms off_uniform
end Flandrin.OpposingTemporal.Stationary.Low.Comparable
