module
public import OpposingLowBandSquare

@[expose] public section

/-! At fixed 2i+3j the input scale is M4^(i+j) and the output index
is 3(i+j)−(2i+3j). This permits a square sum on the entire strip
(Mq)²ρ³ ≤ 1, including the endpoint where the mass is of order one. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e M C K δ L c₀ l : ℝ} {j : ℕ} {H : VAmplitude}
variable {χ ψE : ℝ → ℝ}

theorem actual_direct_square (hp : Panel a b c d r) (hh : ChartMask a b c d (actualChart H))
    (he : 0 < e) (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (hc : 0 < c₀) (hc' : c₀ ≤ 1/24) (hl : l ≤ 1/16) (hK : 0 ≤ K) (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, 1 ≤ M → ∀ I : Finset ℤ,
      (∀ i ∈ I, dyadic i ≤ 4*l) →
      ∀ J : Finset Triple, (∀ p ∈ J, p.1 ∈ I ∧ dyadic p.2.2 ≤ 1 ∧
        bandMass (dyadicParams M p) ≤ K * detuneWeight (bandScale (dyadicParams M p))) →
      let ψ := fun τ => retainedCut (τ/l)
      SquarePair I (fun i ℓ v f =>
        scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v (tinyUpper M i f)) B := by
  obtain ⟨C,hC,hF⟩ := actual_band_window_cost hp hh he hj hχ hE hs
  have ha := hp.margin.trans hp.left
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ) < 4)
  have hw' : b ≤ a*4^w := by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hw).le
  have := gridCost_pos
  have hn : 0 ≤ overlapFactor w := Real.sqrt_nonneg _
  refine ⟨K*(2*gridCost)*gridCost*C*overlapFactor w,by positivity,?_⟩
  intro M hM I hI J hJ ψ
  refine band_scalar_square (zero_lt_one.trans_le hM) hK hC ha hw' (fun p h => (hJ p h).1)
    (fun p h => (hJ p h).2.2) ?_
  intro p h
  obtain ⟨hi,hρ,_⟩ := hJ p h
  have hq : 2*dyadic p.1 ≤ 1 := by linarith [hI p.1 hi]
  have hψ : Continuous ψ :=
    retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
  exact hF (dyadicParams M p) hM (dyadic_pos _) (by change dyadic p.1 ≤ 1; linarith)
    (dyadic_pos _) hρ (dyadic_pos _) (1/2) l L c₀ ψ (fun _ => retained_cut_range _)
    (actualShell_low (dyadic_pos _) hq hc (by linarith) (by linarith) hψ
      (fun _ => retained_cut_range _))

theorem light_band_mass {p : Params} (hK : 0 ≤ K) (hρ : 0 ≤ p.rho)
    (hη : p.eta ≤ K*p.rho) (hs : bandScale p ≤ 1) :
    bandMass p ≤ (2*K) * detuneWeight (bandScale p) := by
  have h₀ : 0 ≤ bandScale p := by unfold bandScale; positivity
  have h₁ : bandScale p ≤ √(bandScale p) :=
    (Real.le_sqrt h₀ h₀).mpr (by nlinarith)
  calc
    _ ≤ p.lambda^2*p.rho^2*(K*p.rho) := mul_le_mul_of_nonneg_left hη (by positivity)
    _ = K*bandScale p := by unfold bandScale; ring
    _ ≤ K*√(bandScale p) := mul_le_mul_of_nonneg_left h₁ hK
    _ ≤ _ := by
      rw [detuneWeight,← mul_div_assoc,le_div_iff₀ (by positivity)]
      have hx := mul_le_mul_of_nonneg_left hs (show 0 ≤ K*√(bandScale p) by positivity)
      linarith only [hx]

end Flandrin.OpposingTemporal.Stationary.Low
