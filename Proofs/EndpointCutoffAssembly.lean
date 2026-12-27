module
public import EndpointInterior
public import WignerEndpointCutoffErrorDot

@[expose] public section

/-!
# Completion of the finite left endpoint argument

The Gaussian used for the derivative estimates and the one obtained
from the centered carrier agree as Schwartz functions by injectivity
of the L² embedding. Consequently the cutoff estimate is exactly the
error bound in the localized index argument.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory Filter Real
open scoped SchwartzMap

theorem endpointPacket_eq_modPacket {M : ℝ} (hM : 0 < M) (x m : ℝ) :
    endpointPacketDot M x m hM = modPacket (√(1/M)) x m := by
  apply SchwartzMap.injective_toLp (p := 2) two_ne_zero (volume : Measure ℝ)
  exact (endpointPacket_toLp_dot M x m hM).trans (modPacket_toLp (√(1/M)) x m).symm

set_option maxHeartbeats 600000 in
theorem endpoint_cutoff_bounds (D : Set ℝ) (f : ℝ → ℝ) :
    EndpointCutoffBounds D f := by
  intro I χ _ R r hR hr
  refine ⟨r^2/8, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),endpointCutPair_decay_dot χ.val R r hR hr]
    with M hM h
  intro x y m n hx hy hm hn hχx hχy
  have he := h hM x y m n hx hy hm hn hχx hχy (endpointProperRegionDot D f)
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  rw [endpointPacket_eq_modPacket hp x m, endpointPacket_eq_modPacket hp y n,
    show -r^2*M/8 = -(r^2/8)*M by ring] at he
  exact he

theorem finiteLeftEndpointExclusion : FiniteLeftEndpointExclusion :=
  finiteLeftEndpointExclusion_of_cutoff endpoint_cutoff_bounds

#print axioms endpointPacket_eq_modPacket
#print axioms endpoint_cutoff_bounds
#print axioms finiteLeftEndpointExclusion
end Wigner.NegativeCorrection
