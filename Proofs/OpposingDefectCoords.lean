module
public import OpposingDefectInverse

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

def scale (ρ U : ℝ) := |4-U|+ρ^2

def location (s : Params) (U W : ℝ) : Args :=
  ((s.q/s.rho,s.detune/s.rho),s.rho,U,W,(4-U)/scale s.rho U,s.rho^2/scale s.rho U)

def away (β a b ρ U : ℝ) :=
  4-U ∉ Icc (lower β a*ρ^2) (upper β b*ρ^2)

variable {s : Params} {β δ μ a b c d L ρ r U W z g : ℝ}

theorem scale_pos (h : 0 < ρ) (U : ℝ) : 0 < scale ρ U := by
  unfold scale
  positivity

theorem location_coord (h : 0 < s.rho) (U W z : ℝ) :
    coord (location s U W,z) = (s.freq,z) := by
  simp [location,coord,Params.freq,mul_div_cancel₀ _ h.ne']

theorem location_mem (h : Shell δ L s) (hg : g ∈ gBand)
    (hq : s.q ≤ r*s.rho) (he : 2*s.eta ≤ r*s.rho)
    (hu : U ∈ Icc c d) (hw : W ∈ Icc a b)
    (ho : away β a b s.rho U) :
    location (withG s g) U W ∈ disk r ×ˢ frame β a b c d := by
  have hr := h.rho
  have hs := scale_pos hr U
  refine ⟨disk_mem (div_nonneg h.q.le hr.le) ((div_le_iff₀ hr).mpr hq) ?_,
    ⟨⟨⟨hr.le,h.rho_le⟩,hu,hw,?_,?_⟩,?_⟩,?_⟩
  · change |s.eta*g/s.rho| ≤ r
    rw [abs_div,abs_of_pos hr,abs_mul,abs_of_pos h.eta,div_le_iff₀ hr,mul_comm]
    exact (mul_le_mul_of_nonneg_right hg.2 h.eta.le).trans he
  · change (4-U)/scale s.rho U ∈ Icc (-1:ℝ) 1
    apply abs_le.mp
    rw [abs_div,abs_of_pos hs,div_le_one hs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · exact ⟨div_nonneg (sq_nonneg _) hs.le,
      (div_le_one hs).mpr (le_add_of_nonneg_left (abs_nonneg _))⟩
  · change |(4-U)/scale s.rho U|+s.rho^2/scale s.rho U = 1
    rw [abs_div,abs_of_pos hs,← add_div]
    exact div_self hs.ne'
  · unfold away at ho
    rcases not_and_or.mp ho with h₁|h₂
    · left
      change (4-U)/scale s.rho U ≤ lower β a*(s.rho^2/scale s.rho U)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_of_not_ge h₁) hs.le
    · right
      change upper β b*(s.rho^2/scale s.rho U) ≤ (4-U)/scale s.rho U
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_of_not_ge h₂) hs.le

theorem alpha_deriv (hb : Band β δ μ) (hv : Valid δ s) (hz : z ∈ times) (U W : ℝ) :
    HasDerivAt (s.alphaZ β)
      (1/4 + s.rho^2*dz (correction β) (location s U W,z)) z := by
  have hx : coord (location s U W,z) ∈ normalizedDomain β := by
    rw [location_coord hv.radial]
    exact hb.domain (show (s.freq,z) ∈ disk δ ×ˢ times from ⟨hv.member,hz⟩)
  have hh := ((hasDerivAt_id' z).div_const 4).add
    ((dz_deriv (correction_smooth hx)).const_mul (s.rho^2))
  apply hh.congr_of_eventuallyEq
  have hp : Continuous (fun t : ℝ => coord (location s U W,t)) :=
    coord_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [hp.continuousAt ((normalizedDomain_open β).mem_nhds hx)] with t ht
  have he := correction_eq ht
  dsimp only at he
  rw [location_coord hv.radial] at he
  exact he

#print axioms location_coord
#print axioms location_mem
#print axioms alpha_deriv

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
