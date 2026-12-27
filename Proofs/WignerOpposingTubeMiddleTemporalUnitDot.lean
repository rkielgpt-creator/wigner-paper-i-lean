module
public import WignerOpposingTubeMiddleTemporalPacketDot
public import WignerOpposingTubeTemporalSmallFieldDot
public import OpposingTemporalLocalLemma

@[expose] public section

/-! Actual equal-energy intermediate and high middle-angle temporal
estimates. The threshold is selected before R,q,η,g,θ; the amplitude
constant also precedes those parameters. The angular phase is the
literal physical cosine term, with p=q and λ=Rq, ρ=1. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory
open Flandrin.OpposingTemporal Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingCutoff
open Flandrin.OpposingTemporal.Stationary.Low (LowPlateauDot)
open scoped ContDiff Topology

structure TubeMiddleIndexDot (high : Bool) (ηmax gmin G s : ℝ) where
  R : ℝ
  q : ℝ
  η : ℝ
  g : ℝ
  θ : ℝ
  R_one : 1≤R
  q_one : 1≤q
  retained : q^2≤R
  detuning : 1≤R*η
  η_pos : 0<η
  η_le : η≤ηmax
  g_lower : gmin≤|g|
  g_upper : |g|≤G
  mid : high=false→q=1
  angle : θ∈Icc (0:ℝ) (2*Real.pi)
  small : q*η≤s

theorem tube_middle_band_index_bound_dot
    {high : Bool} {ηmax gmin G s : ℝ}
    (i : TubeMiddleIndexDot high ηmax gmin G s) :
    |i.η*i.g|≤ηmax*G := by
  rw [abs_mul,abs_of_pos i.η_pos]
  exact mul_le_mul i.η_le i.g_upper (abs_nonneg _) (i.η_pos.le.trans i.η_le)

def tubeMiddleBandIndexDot {high : Bool} {ηmax gmin G s : ℝ}
    (i : TubeMiddleIndexDot high ηmax gmin G s) :
    TubeTemporalParam (ηmax*G) :=
  tubeTemporalBandIndex i.q_one (tube_middle_band_index_bound_dot i)

theorem tube_middle_g_signed_band_dot
    {high : Bool} {ηmax gmin G s : ℝ}
    (i : TubeMiddleIndexDot high ηmax gmin G s) :
    i.g∈tubeAngularSignedBand gmin G := by
  unfold tubeAngularSignedBand
  rcases le_total 0 i.g with hp|hn
  · exact Or.inr ⟨by simpa [abs_of_nonneg hp] using i.g_lower,
      by simpa [abs_of_nonneg hp] using i.g_upper⟩
  · exact Or.inl ⟨by linarith [i.g_upper,abs_of_nonpos hn],
      by linarith [i.g_lower,abs_of_nonpos hn]⟩

def tubeMiddlePhaseDot (e q η g θ : ℝ) (z w t : ℝ) : ℝ :=
  temporalPhase
    (fun z=>highA (shearB e) ((1/q,η*g),z))
    (fun z=>highC (shearB e) ((1/q,η*g),z))
    (tubeTemporalMiddlePhase g θ (q*η)) 1 z w t

theorem tube_middle_phase_literal_dot (e q η g θ z w t : ℝ) :
    tubeMiddlePhaseDot e q η g θ z w t =
      z-highA (shearB e) ((1/q,η*g),z)*t-
        highC (shearB e) ((1/q,η*g),z)*w+
        (q*η)*g*Real.sqrt t*Real.sqrt w*Real.cos θ := by
  simp only [tubeMiddlePhaseDot,temporalPhase,tubeTemporalMiddlePhase,
    tubeAngularFieldMiddleValue,tubeAngularFieldA,one_pow,one_mul,mul_one]
  ring

theorem tube_middle_phase_family_dot
    {high : Bool} {ηmax gmin G s : ℝ} (e : ℝ)
    (i : TubeMiddleIndexDot high ηmax gmin G s) :
    temporalPhase (tubeTemporalA (shearB e) (tubeMiddleBandIndexDot i))
      (tubeTemporalC (shearB e) (tubeMiddleBandIndexDot i))
      (tubeTemporalMiddlePhase i.g i.θ (i.q*i.η)) 1 =
      tubeMiddlePhaseDot e i.q i.η i.g i.θ := rfl

/-- Literal physical middle-angle temporal operator at each fixed θ.
For all retained scales with h=qη small, the actual Lemma 6.2 setup,
small field, and amplitude are constructed rather than assumed.
The rough and refined bounds are both the author's estimates. -/
theorem tube_middle_actual_temporal_unit_dot
    (high : Bool) (e Q : ℝ) (j : ℕ)
    {L : ℝ} (hL : 0<L) {χ : ℝ→ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχS : tsupport χ⊆Icc (-1/(16*shearB e)) (1/(16*shearB e)))
    {ζ : ℝ→ℝ} (hζ : LowPlateauDot ζ) {FreqMid : ℝ→ℝ} (hMid : ContDiff ℝ ∞ FreqMid)
    {D E : ℝ×ℝ→ℝ} (hD : ContDiff ℝ ∞ D) (hE : ContDiff ℝ ∞ E)
    {z₀ z₁ a b c d ηmax gmin G r : ℝ}
    (hηmax : 0≤ηmax) (hgmin : 0<gmin) (hG : 0≤G)
    (hz : z₀≤z₁) (hab : a≤b) (hcd : c≤d)
    (hr : 0<r) (hzr : 0<z₀-r) (har : 0<a-r) (hcr : 0<c-r)
    (hDS : tsupport D⊆Icc z₀ z₁×ˢ univ) (hES : tsupport E⊆Ioo c d×ˢ Ioo a b)
    (hz2 : high=true→z₁≤2)
    (hsmall : 2*shearB e*(ηmax*G)≤1)
    (hsmall2 : shearB e*(ηmax*G)^2<1) :
    ∃ s : ℝ,0<s ∧ s≤1 ∧ ∃ K J : ℝ,0≤K ∧ 0≤J ∧
      ∀ i : TubeMiddleIndexDot high ηmax gmin G s,
        estimates a b z₀ z₁ (i.R*i.q) i.q 1 K J
          (tubeMiddlePhaseDot e i.q i.η i.g i.θ)
          (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E i.R i.q i.η i.g i.θ) := by
  have hb : 0<shearB e := by unfold shearB; positivity
  obtain ⟨m,A,setup,ht,hcurve⟩ := tube_temporal_unit_timeData_dot
    hb (mul_nonneg hηmax hG) hsmall2 hab hcd hz hr hzr
  have hA : 0≤A+1 := by linarith [setup.one]
  obtain ⟨ε,hε,hunit⟩:=Local.unit setup hA
  obtain ⟨s,hs,hs1,hfield⟩:=tube_temporal_middle_smallField_dot
    (a:=a) (b:=b) (c:=c) (d:=d) (g₀:=gmin) (G:=G) har hcr hε
  let ι:=TubeMiddleIndexDot high ηmax gmin G s
  let α := fun i : ι=>tubeTemporalA (shearB e) (tubeMiddleBandIndexDot i)
  let γ := fun i : ι=>tubeTemporalC (shearB e) (tubeMiddleBandIndexDot i)
  let φ := fun i : ι=>tubeTemporalMiddlePhase i.g i.θ (i.q*i.η)
  have ht' : TimeData setup (fun _ : ι=>1) α γ :=
    tube_temporal_TimeData_pre_dot ht tubeMiddleBandIndexDot
  have hc' : Curve z₀ z₁ r (fun _ : ι=>1) α (A+1) :=
    tube_temporal_Curve_pre_dot hcurve tubeMiddleBandIndexDot
  have hf' : SmallField a b c d r φ ε :=
    hfield ι (fun i=>i.g) (fun i=>i.θ) (fun i=>i.q*i.η)
      tube_middle_g_signed_band_dot (fun i=>i.angle)
      (fun i=>⟨mul_nonneg (zero_le_one.trans i.q_one) i.η_pos.le,i.small⟩)
  obtain ⟨C,_hC,hpacket⟩ := tube_middle_actual_packet_uniform_dot high e Q j
    hL hχ hχS hζ hMid hD hE (by linarith : 0<z₀)
    (by linarith : 0<a) (by linarith : 0<c) hηmax hgmin hG hz hab hcd
    hDS hES hz2 hsmall hsmall2
  obtain ⟨K,J,hest⟩:=hunit ι α γ φ ht' hc' hf' C
  refine ⟨s,hs,hs1,max K 0,max J 0,le_max_right _ _,le_max_right _ _,?_⟩
  intro i
  have hp:=hpacket i.R_one i.q_one i.retained i.detuning i.η_pos i.η_le
    i.g_lower i.g_upper i.mid i.angle
  have h:=hest i i.q (i.R*i.q)
    (tubeMiddleTemporalHDot high e L Q j χ ζ FreqMid D E i.R i.q i.η i.g i.θ) hp
  have he : temporalPhase (α i) (γ i) (φ i) 1 =
      tubeMiddlePhaseDot e i.q i.η i.g i.θ := tube_middle_phase_family_dot e i
  rw [he] at h
  intro f
  obtain ⟨hm,hu,hv⟩:=h f
  exact ⟨hm, hu.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)) (norm_nonneg _)),
    hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left J 0) (Real.sqrt_nonneg _)) (norm_nonneg _))⟩

#print axioms tube_middle_band_index_bound_dot
#print axioms tube_middle_g_signed_band_dot
#print axioms tube_middle_phase_literal_dot
#print axioms tube_middle_phase_family_dot
#print axioms tube_middle_actual_temporal_unit_dot
end Wigner.Opposing.Tube
end
