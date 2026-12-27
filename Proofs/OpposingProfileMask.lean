module
public import OpposingProfileWindow

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {s T : ℝ}

/-- Signed detuning and annular input energy, with a positive-time
guard. The radial factors use squared radii. -/
def shellProfile (s T : ℝ) (x : VPoint) : ℂ :=
  ((profileOutput s T x.1.2.2 * actualZ x.2 * profileInput T x.1.1 *
    chartGuard x.1.2.1:ℝ):ℂ)

theorem profile_panel (hs : 0 < s) (hT : 0 < T) :
    ∃ r, Panel (T^2/8) (4*T^2) (s^2/8) (4*T^2+s^2) r :=
  panel_exists (by positivity) (by positivity) (by linarith [sq_nonneg T])
    (by linarith [sq_nonneg T,sq_nonneg s])

theorem profile_chart (hs : 0 < s) (hT : 0 < T) :
    ChartMask (T^2/8) (4*T^2) (s^2/8) (4*T^2+s^2) (actualChart (shellProfile s T)) := by
  obtain ⟨hi,ho⟩ := profile_windows_smooth s T
  have hb := actualBump_plateau.smooth
  have hz : ContDiff ℝ ∞ actualZ := hb.sub (hb.comp
    (show ContDiff ℝ ∞ (fun z : ℝ => 2*z) by fun_prop))
  have hg : ContDiff ℝ ∞ chartGuard := hb.comp
    (show ContDiff ℝ ∞ (fun z : ℝ => (z-5/4)/(3/4)) by fun_prop)
  let S := Icc (T^2/4) (2*T^2) ×ˢ (Icc (1/2:ℝ) 2 ×ˢ Icc (s^2/4) (2*T^2))
  refine ⟨?_,⟨S,isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc),?_,?_⟩,?_⟩
  · unfold actualChart shellProfile
    refine (Complex.ofRealCLM.contDiff.comp (f:=fun x : VPoint =>
      profileOutput s T x.1.2.2 * actualZ x.2 * profileInput T x.1.1 *
        chartGuard x.1.2.1) ?_).mul (Complex.ofRealCLM.contDiff.comp
      (f:=fun x : VPoint => actualZ x.1.2.1) ?_) <;> fun_prop
  · intro p hp
    have ht := sq_pos_of_pos hT
    have hu := sq_pos_of_pos hs
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2.1,
      by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
  · intro p hp g
    by_contra hn
    have hv : profileInput T p.1 ≠ 0 :=
      fun h => hn (by simp [actualChart,shellProfile,h])
    have hu : profileOutput s T p.2.2 ≠ 0 :=
      fun h => hn (by simp [actualChart,shellProfile,h])
    have hw : p.2.1 ∈ Icc (1/2:ℝ) 2 := by
      by_contra he
      apply hn
      simp only [actualChart,shellProfile,← Complex.ofReal_mul,
        mul_assoc _ (chartGuard _),chartGuard_off he,mul_zero,Complex.ofReal_zero]
    exact hp ⟨profile_input_support hT hv,hw,profile_output_support hs hT hu⟩
  · intro p g h
    have ht : actualZ g = 0 := Classical.byContradiction fun hn =>
      h (retained_shell_support g hn)
    simp [actualChart,shellProfile,ht]

#print axioms profile_panel
#print axioms profile_chart
end Flandrin.OpposingTemporal.Stationary.Low
