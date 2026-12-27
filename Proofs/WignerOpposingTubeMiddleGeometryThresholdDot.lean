module
public import WignerOpposingTubeMiddleTemporalUnitDot

@[expose] public section

/-! Geometry-first public quantifier order for the actual middle
angular temporal family. The small field threshold precedes the
choice of χ, D, E, frequency cutoffs or amplitude constants. This is
needed in §6.4–6.6: choose the retained qη upper cutoff (high), and
the narrow physical detuning cutoff (intermediate), before forming
the actual packets. The estimate itself is exactly Local.unit. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

/-- Actual middle field threshold depends only on the time and energy
collars and the compact signed detuning geometry, not on any eventual
amplitude or physical cutoff. -/
theorem tube_middle_unit_geometry_threshold_dot
    (high : Bool) (e : ℝ) {z₀ z₁ a b c d ηmax gmin G r : ℝ}
    (hηmax : 0≤ηmax) (hG : 0≤G)
    (hz : z₀≤z₁) (hab : a≤b) (hcd : c≤d)
    (hr : 0<r) (hzr : 0<z₀-r) (har : 0<a-r) (hcr : 0<c-r)
    (hsmall2 : shearB e*(ηmax*G)^2<1) :
    ∃ s : ℝ,0<s ∧ s≤1 ∧
      ∀ C : ℝ,∃ K J : ℝ,0≤K ∧ 0≤J ∧
        ∀ (i : TubeMiddleIndexDot high ηmax gmin G s) (H : ℝ→ℝ→ℝ→ℂ),
          Packet a b c d z₀ z₁ C (i.R*i.q) i.q 1 H →
          estimates a b z₀ z₁ (i.R*i.q) i.q 1 K J
            (tubeMiddlePhaseDot e i.q i.η i.g i.θ) H := by
  have hb : 0<shearB e:=by unfold shearB; positivity
  obtain ⟨m,A,setup,ht,hcurve⟩:=tube_temporal_unit_timeData_dot
    hb (mul_nonneg hηmax hG) hsmall2 hab hcd hz hr hzr
  have hA : 0≤A+1:=by linarith [setup.one]
  obtain ⟨ε,hε,hunit⟩:=Local.unit setup hA
  obtain ⟨s,hs,hs1,hfield⟩:=tube_temporal_middle_smallField_dot
    (a:=a) (b:=b) (c:=c) (d:=d) (g₀:=gmin) (G:=G) har hcr hε
  let ι:=TubeMiddleIndexDot high ηmax gmin G s
  let α:=fun i : ι=>tubeTemporalA (shearB e) (tubeMiddleBandIndexDot i)
  let γ:=fun i : ι=>tubeTemporalC (shearB e) (tubeMiddleBandIndexDot i)
  let φ:=fun i : ι=>tubeTemporalMiddlePhase i.g i.θ (i.q*i.η)
  have ht' : TimeData setup (fun _ : ι=>1) α γ :=
    tube_temporal_TimeData_pre_dot ht tubeMiddleBandIndexDot
  have hc' : Curve z₀ z₁ r (fun _ : ι=>1) α (A+1) :=
    tube_temporal_Curve_pre_dot hcurve tubeMiddleBandIndexDot
  have hf' : SmallField a b c d r φ ε :=
    hfield ι (fun i=>i.g) (fun i=>i.θ) (fun i=>i.q*i.η)
      tube_middle_g_signed_band_dot (fun i=>i.angle)
      (fun i=>⟨mul_nonneg (zero_le_one.trans i.q_one) i.η_pos.le,i.small⟩)
  refine ⟨s,hs,hs1,?_⟩
  intro C
  obtain ⟨K,J,hest⟩:=hunit ι α γ φ ht' hc' hf' C
  refine ⟨max K 0,max J 0,le_max_right _ _,le_max_right _ _,?_⟩
  intro i H hp
  have h:=hest i i.q (i.R*i.q) H hp
  have he : temporalPhase (α i) (γ i) (φ i) 1 =
      tubeMiddlePhaseDot e i.q i.η i.g i.θ:=tube_middle_phase_family_dot e i
  rw [he] at h
  intro f
  obtain ⟨hm,hu,hv⟩:=h f
  exact ⟨hm,hu.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)) (norm_nonneg _)),
    hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left J 0) (Real.sqrt_nonneg _)) (norm_nonneg _))⟩

/-- The geometry-first threshold specializes to every subsequent
permitted actual amplitude. Thus, after fixing s, the time detuning
cutoff χ can be narrowed without any circular dependence of s on the
derivatives of χ. The actual C, K and J may depend on those later
cutoffs, as in the manuscript. -/
theorem tube_middle_actual_unit_geometry_first_dot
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
            ∀ i : TubeMiddleIndexDot high ηmax gmin G s,
              estimates a b z₀ z₁ (i.R*i.q) i.q 1 K J
                (tubeMiddlePhaseDot e i.q i.η i.g i.θ)
                (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E
                  i.R i.q i.η i.g i.θ) := by
  obtain ⟨s,hs,hs1,hunit⟩:=tube_middle_unit_geometry_threshold_dot
    (gmin:=gmin) high e hηmax hG hz hab hcd hr hzr har hcr hsmall2
  refine ⟨s,hs,hs1,?_⟩
  intro Q j L hL χ hχ hχS ζ hζ FreqMid hMid D E hD hE hDS hES
  obtain ⟨C,_hC,hpacket⟩:=tube_middle_actual_packet_uniform_dot high e Q j
    hL hχ hχS hζ hMid hD hE (by linarith : 0<z₀)
    (by linarith : 0<a) (by linarith : 0<c) hηmax hgmin hG hz hab hcd
    hDS hES hz2 hsmall hsmall2
  obtain ⟨K,J,hK,hJ,hest⟩:=hunit C
  refine ⟨K,J,hK,hJ,?_⟩
  intro i
  exact hest i _ (hpacket i.R_one i.q_one i.retained i.detuning i.η_pos i.η_le
    i.g_lower i.g_upper i.mid i.angle)

#print axioms tube_middle_unit_geometry_threshold_dot
#print axioms tube_middle_actual_unit_geometry_first_dot
end Wigner.Opposing.Tube
end
