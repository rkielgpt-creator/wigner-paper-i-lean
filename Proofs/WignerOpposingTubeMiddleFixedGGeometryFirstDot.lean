module
public import WignerOpposingTubeMiddleFixedGPhysicalAdapterDot
public import WignerOpposingTubeMiddleGeometryThresholdDot

@[expose] public section

/-! Geometry-first literal fixed-g middle-angle endpoint for the
author's equal-energy regime combination. The field threshold is
fixed before all physical cutoffs; afterward the already proved
fixed-angle Packet/Local.unit family, its actual θ integration,
and the exact fixed-g continuous-input square transport are composed.
No new analytic estimate and no critical/nonstationary sector sum. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

theorem tube_middle_actual_fixedg_geometry_first_dot
    (high : Bool) (e : ℝ) {z₀ z₁ a b c d ηmax gmin G r : ℝ}
    (hηmax : 0≤ηmax) (hgmin : 0<gmin) (hG : 0≤G)
    (hz : z₀≤z₁) (hab : a≤b) (hcd : c≤d)
    (hr : 0<r) (hzr : 0<z₀-r) (har : 0<a-r) (hcr : 0<c-r)
    (hz2 : high=true→z₁≤2)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1) :
    ∃ s : ℝ,0<s ∧ s≤1 ∧
      ∀ (Q : ℝ) (j : ℕ)
        {L : ℝ},0<L→∀ {χ : ℝ→ℂ},ContDiff ℝ ∞ χ→
        tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e))→
        ∀ {ζ : ℝ→ℝ},LowPlateauDot ζ→∀ {FreqMid : ℝ→ℝ},ContDiff ℝ ∞ FreqMid→
        ∀ {D E : ℝ×ℝ→ℝ},ContDiff ℝ ∞ D→ContDiff ℝ ∞ E→
          tsupport D⊆Icc z₀ z₁×ˢ univ→tsupport E⊆Ioo c d×ˢ Ioo a b→
          ∃ K J : ℝ,0≤K ∧ 0≤J ∧
            ∀ {R q η g : ℝ},1≤R→1≤q→q^2≤R→1≤R*η→
              0<η→η≤ηmax→gmin≤|g|→|g|≤G→(high=false→q=1)→q*η≤s→
              ∀ (l : ℕ) (f : C(TubeEnergyInterval a b,ℂ)),
                let B := ∫ u : TubeEnergyInterval c d,
                  ‖∫ v : TubeEnergyInterval a b,
                    tubeHighFixedGPacketValueDot (tubeEnergyMeasure z₀ z₁) (tubeBandZCoordDot z₀ z₁)
                      high e L Q j l χ ζ FreqMid D E R q η g v u*f v ∂tubeEnergyMeasure a b‖^2
                    ∂tubeEnergyMeasure c d
                let N := ∫ v : TubeEnergyInterval a b,‖f v‖^2 ∂tubeEnergyMeasure a b
                B≤(K*Real.sqrt (R*q))^2*N ∧ B≤(J*Real.sqrt q)^2*N := by
  obtain ⟨s,hs,hs1,hunit⟩:=tube_middle_actual_unit_geometry_first_dot high e
    hηmax hgmin hG hz hab hcd hr hzr har hcr hz2 hsmall hsmall2
  refine ⟨s,hs,hs1,?_⟩
  intro Q j L hL χ hχ hχS ζ hζ FreqMid hMid D E hD hE hDS hES
  obtain ⟨K₀,J₀,hK₀,hJ₀,hest⟩:=hunit Q j hL hχ hχS hζ hMid hD hE hDS hES
  obtain ⟨K,J,hK,hJ,hbounds⟩:=tube_middle_actual_angular_bounds_of_unit_dot
    high e Q j hL hχ hζ hMid hD hE hηmax hgmin hG hz hr hzr har hcr hDS hES
    hsmall hsmall2 hK₀ hJ₀ hest
  refine ⟨K,J,hK,hJ,?_⟩
  exact tube_middle_actual_fixedg_radial_square_of_angular_dot high e Q j
    hL hχ hζ hMid hD hE hηmax hgmin hG hz hr hzr har hcr hDS hES
    hsmall hsmall2 hK hJ hbounds

#print axioms tube_middle_actual_fixedg_geometry_first_dot
end Wigner.Opposing.Tube
end
