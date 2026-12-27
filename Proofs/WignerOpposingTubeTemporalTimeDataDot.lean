module
public import WignerOpposingTubeHighCollarDot
public import OpposingTemporalLocalLemma
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

/-! # Actual common temporal TimeData on a positive collar

The high coefficient chart includes intermediate frequency by taking
q=1 and retaining its constant radial unitary multipliers. The actual
normalized joint derivatives from HighCollarDot are restricted along
the z-line, with no derivative losses or global smoothness assumption
on the totalized square root and divisions. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set
open scoped ContDiff Topology
open Flandrin.OpposingTemporal.Stationary.Local

def tubeTemporalZ : ℝ →ₗᵢ[ℝ] BandPoint where
  toLinearMap :=
    {toFun := fun z => ((0,0),z)
     map_add' := by intro x y; simp
     map_smul' := by intro c z; simp}
  norm_map' := by
    intro z
    change ‖(((0, 0), z) : BandPoint)‖ = ‖z‖
    simp [Prod.norm_def]

theorem tubeTemporalZ_apply_dot (z : ℝ) :
    tubeTemporalZ z=((0,0),z) := rfl

theorem tubeTemporalZ_shift_dot (p : ℝ×ℝ) (z : ℝ) :
    (p,0)+tubeTemporalZ z=(p,z) := by
  rw [tubeTemporalZ_apply_dot]
  simp

/-- The affine z-line has norm-one linear part, and the original
ordinary joint jets control all ordinary line jets at any point of
the positive open domain. The proof uses only local smoothness. -/
theorem tube_temporal_restrict_jet_dot
    {U : Set BandPoint} (hU : IsOpen U)
    {f : BandPoint→ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {p : ℝ×ℝ} {z : ℝ} (hz : (p,z)∈U) :
    ContDiffAt ℝ ∞ (fun v : ℝ=>f (p,v)) z ∧
      ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (fun v : ℝ=>f (p,v)) z‖≤
        ‖iteratedFDeriv ℝ n f (p,z)‖ := by
  let L := tubeTemporalZ.toContinuousLinearMap
  let u : BandPoint := (p,0)
  let g := fun y : BandPoint=>f (u+y)
  let V : Set BandPoint := (fun y : BandPoint=>u+y) ⁻¹' U
  let W : Set ℝ := L ⁻¹' V
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hW : IsOpen W := hV.preimage L.continuous
  have hs (v : ℝ) : u+L v=(p,v) := tubeTemporalZ_shift_dot p v
  have hzV : L z∈V := by
    change u+L z∈U
    rwa [hs]
  have hzW : z∈W := hzV
  have hg : ContDiffOn ℝ ∞ g V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx=>hx)
  have hgAt : ContDiffAt ℝ ∞ g (L z) := hg.contDiffAt (hV.mem_nhds hzV)
  have hxAt : ContDiffAt ℝ ∞ (g ∘ L) z := hgAt.comp z L.contDiff.contDiffAt
  have he : (g ∘ L)=(fun v : ℝ=>f (p,v)) := by
    funext v
    change f (u+L v)=f (p,v)
    rw [hs]
  constructor
  · rwa [←he]
  · intro n
    have hD : iteratedFDerivWithin ℝ n (g ∘ L) W z=
        (iteratedFDerivWithin ℝ n g V (L z)).compContinuousLinearMap (fun _=>L) :=
      L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn
        hW.uniqueDiffOn hzV (show (n:ℕ∞ω)≤∞ by simp)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn
      (hxAt.of_le (by simp)) hzW,
      iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
        (hgAt.of_le (by simp)) hzV] at hD
    have hshift : iteratedFDeriv ℝ n g (L z)=iteratedFDeriv ℝ n f (p,z) := by
      change iteratedFDeriv ℝ n (fun y : BandPoint=>f (u+y)) (L z)=_
      rw [iteratedFDeriv_comp_add_left,hs]
    rw [←he,hD]
    exact (ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le
      (iteratedFDeriv ℝ n g (L z)) (fun _=>tubeTemporalZ)).trans_eq
        (congrArg norm hshift)

abbrev TubeTemporalParam (δ : ℝ) :=
  ↥((Icc (0:ℝ) 1) ×ˢ Icc (-δ) δ)

def tubeTemporalA (b : ℝ) {δ : ℝ} (i : TubeTemporalParam δ) (z : ℝ) : ℝ :=
  highA b ((i:ℝ×ℝ),z)

def tubeTemporalC (b : ℝ) {δ : ℝ} (i : TubeTemporalParam δ) (z : ℝ) : ℝ :=
  highC b ((i:ℝ×ℝ),z)

/-- One literal family index covers q=1 in the intermediate range
and q≥1 in the high range, with the actual signed physical detuning. -/
def tubeTemporalBandIndex {δ q γ : ℝ} (hq : 1≤q) (hγ : |γ|≤δ) :
    TubeTemporalParam δ :=
  ⟨(1/q,γ),⟨⟨by positivity,
    (div_le_iff₀ (by linarith : 0<q)).mpr (by simpa using hq)⟩,abs_le.mp hγ⟩⟩

theorem tubeTemporalBandIndex_val_dot {δ q γ : ℝ} (hq : 1≤q) (hγ : |γ|≤δ) :
    (tubeTemporalBandIndex hq hγ : ℝ×ℝ)=(1/q,γ) := rfl

/-- The compact common class is deliberately larger than the open
time collar. Thus any fixed positive intermediate interval or a
dyadic high interval with smooth interior support can be used. -/
theorem tube_temporal_time_controls_dot {b δ z₀ z₁ r : ℝ}
    (hb : 0<b) (hδ : 0≤δ) (hsmall : b*δ^2<1)
    (hz : z₀≤z₁) (hr : 0<r) (hl : 0<z₀-r) :
    ∃ m : ℝ, 0<m ∧
      Control (collar z₀ z₁ r) (tubeTemporalA (δ:=δ) b) ∧
      Control (collar z₀ z₁ r) (tubeTemporalC (δ:=δ) b) ∧
      ∀ (i : TubeTemporalParam δ), ∀ z∈collar z₀ z₁ r,
        m≤deriv (tubeTemporalA b i) z ∧ m≤deriv (tubeTemporalC b i) z := by
  let K : Set BandPoint := (Icc (0:ℝ) 1×ˢ Icc (-δ) δ)×ˢ Icc (z₀-r) (z₁+r)
  obtain ⟨m,hm,hK,hjets⟩ := tube_high_collar_uniform hb hδ hsmall hl
    (show z₀-r≤z₁+r by linarith)
  have hmem (i : TubeTemporalParam δ) {z : ℝ} (hz' : z∈collar z₀ z₁ r) :
      ((i:ℝ×ℝ),z)∈K := by
    change z∈Ioo (z₀-r) (z₁+r) at hz'
    exact ⟨i.property,⟨hz'.1.le,hz'.2.le⟩⟩
  have hdom (i : TubeTemporalParam δ) {z : ℝ} (hz' : z∈collar z₀ z₁ r) :
      ((i:ℝ×ℝ),z)∈normalizedDomain b := (hK _ (hmem i hz')).1
  have ha (i : TubeTemporalParam δ) {z : ℝ} (hz' : z∈collar z₀ z₁ r) :=
    tube_temporal_restrict_jet_dot (normalizedDomain_open b)
      (highA_smooth hb) (hdom i hz')
  have hc (i : TubeTemporalParam δ) {z : ℝ} (hz' : z∈collar z₀ z₁ r) :=
    tube_temporal_restrict_jet_dot (normalizedDomain_open b)
      (highC_smooth hb) (hdom i hz')
  refine ⟨m,hm,⟨fun i _ hz'=> (ha i hz').1,?_⟩,
    ⟨fun i _ hz'=> (hc i hz').1,?_⟩,?_⟩
  · intro n
    obtain ⟨D,hD,hbD⟩:=hjets n
    exact ⟨D,hD.le,fun i _ hz'=> ((ha i hz').2 n).trans
      (hbD _ (hmem i hz')).1⟩
  · intro n
    obtain ⟨D,hD,hbD⟩:=hjets n
    exact ⟨D,hD.le,fun i _ hz'=> ((hc i hz').2 n).trans
      (hbD _ (hmem i hz')).2⟩
  · intro i z hz'
    have hP:=hK _ (hmem i hz')
    have hA : deriv (tubeTemporalA b i) z=bandDz (highA b) ((i:ℝ×ℝ),z) := by
      exact (bandDz_actual hb .highFirst (hdom i hz')).deriv
    have hC : deriv (tubeTemporalC b i) z=bandDz (highC b) ((i:ℝ×ℝ),z) := by
      exact (bandDz_actual hb .highSecond (hdom i hz')).deriv
    rw [hA,hC]
    exact ⟨hP.2.1.le,hP.2.2.le⟩

/-- The actual author TimeData and Curve at unit energy ratio.
The curvature bound and lower slopes are fixed BEFORE the small
field threshold of Local.unit, independently of subsequent packets. -/
theorem tube_temporal_unit_timeData_dot
    {b δ a bI c d z₀ z₁ r : ℝ}
    (hb : 0<b) (hδ : 0≤δ) (hsmall : b*δ^2<1)
    (hab : a≤bI) (hcd : c≤d) (hz : z₀≤z₁) (hr : 0<r) (hl : 0<z₀-r) :
    ∃ m A : ℝ, ∃ s : Setup a bI c d z₀ z₁ r m A,
      TimeData s (fun _ : TubeTemporalParam δ=>1)
        (tubeTemporalA (δ:=δ) b) (tubeTemporalC (δ:=δ) b) ∧
      Curve z₀ z₁ r (fun _ : TubeTemporalParam δ=>1)
        (tubeTemporalA (δ:=δ) b) (A+1) := by
  obtain ⟨m,hm,ha,hc,hs⟩ := tube_temporal_time_controls_dot hb hδ hsmall hz hr hl
  obtain ⟨A,s,ht,hcurve⟩ := time_bounds (ρ:=fun _ : TubeTemporalParam δ=>(1:ℝ))
    hab hcd hz hr hm ha hc (fun _=>one_pos) (fun _=>le_rfl)
    (fun i z hz'=> (hs i z hz').1) (fun i z hz'=> (hs i z hz').2)
  exact ⟨m,A,s,ht,hcurve⟩

#print axioms tubeTemporalZ_apply_dot
#print axioms tubeTemporalZ_shift_dot
#print axioms tube_temporal_restrict_jet_dot
#print axioms tubeTemporalBandIndex_val_dot
#print axioms tube_temporal_time_controls_dot
#print axioms tube_temporal_unit_timeData_dot

end Wigner.Opposing.Tube
end
