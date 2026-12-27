module
public import WignerOpposingTubeTemporalTimeDataDot
public import WignerOpposingTubeAngularPhaseGeometryDot
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

/-! # Actual small fields in the two-large-energy angular branches

The parameters of the angular critical values are the signed g and
the actual harmonic ratio n/μ. The two critical values are used with
their original scalar phase, and the middle harmonic band uses the
undifferentiated angle. All estimates concern ordinary derivatives
on the author's enlarged positive-energy fieldBox; the small
multiplier is chosen after the author TimeData threshold. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Real
open scoped ContDiff Topology
open Flandrin.OpposingTemporal.Stationary.Local

abbrev TubeAngularFieldPoint := (ℝ×ℝ)×(ℝ×ℝ)

def tubeAngularFieldInsert : (ℝ×ℝ) →ₗᵢ[ℝ] TubeAngularFieldPoint where
  toLinearMap :=
    {toFun := fun x => ((0,0),x)
     map_add' := by intro x y; simp
     map_smul' := by intro c x; simp}
  norm_map' := by
    intro x
    change ‖((0:ℝ×ℝ),x)‖=‖x‖
    simp [Prod.norm_def]

theorem tubeAngularFieldInsert_apply_dot (x : ℝ×ℝ) :
    tubeAngularFieldInsert x=((0,0),x) := rfl

theorem tubeAngularFieldInsert_shift_dot (p x : ℝ×ℝ) :
    (p,0)+tubeAngularFieldInsert x=(p,x) := by
  rw [tubeAngularFieldInsert_apply_dot]
  simp

/-- Exact restriction to an energy pair with all other parameters
fixed. Only a finite-order smooth open neighborhood is chosen for
each derivative, so C∞ at a point is not confused with a common
globally smooth extension. -/
theorem tube_angular_field_slice_jet_dot
    {f : TubeAngularFieldPoint→ℝ} {p x : ℝ×ℝ}
    (hf : ContDiffAt ℝ ∞ f (p,x)) :
    ContDiffAt ℝ ∞ (fun y : ℝ×ℝ=>f (p,y)) x ∧
      ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (fun y : ℝ×ℝ=>f (p,y)) x‖≤
        ‖iteratedFDeriv ℝ n f (p,x)‖ := by
  let L := tubeAngularFieldInsert.toContinuousLinearMap
  let u : TubeAngularFieldPoint := (p,0)
  let g := fun y : TubeAngularFieldPoint=>f (u+y)
  have hs (y : ℝ×ℝ) : u+L y=(p,y) := tubeAngularFieldInsert_shift_dot p y
  have he : (g ∘ L)=(fun y : ℝ×ℝ=>f (p,y)) := by
    funext y
    change f (u+L y)=f (p,y)
    rw [hs]
  have hfAt : ContDiffAt ℝ ∞ (fun y : ℝ×ℝ=>f (p,y)) x :=
    hf.comp x (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hfAt,?_⟩
  intro n
  obtain ⟨U,hU,hx,hfU⟩ := hf.contDiffOn'
    (show (n:ℕ∞ω)≤∞ by simp) (by simp)
  have hF : ContDiffOn ℝ n f U := by simpa using hfU
  let V : Set TubeAngularFieldPoint := (fun y : TubeAngularFieldPoint=>u+y) ⁻¹' U
  let W : Set (ℝ×ℝ) := L ⁻¹' V
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hW : IsOpen W := hV.preimage L.continuous
  have hxV : L x∈V := by
    change u+L x∈U
    rwa [hs]
  have hxW : x∈W := hxV
  have hg : ContDiffOn ℝ n g V :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy=>hy)
  have hgAt : ContDiffAt ℝ n g (L x) := hg.contDiffAt (hV.mem_nhds hxV)
  have hxAt : ContDiffAt ℝ n (g ∘ L) x := hgAt.comp x L.contDiff.contDiffAt
  have hD : iteratedFDerivWithin ℝ n (g ∘ L) W x=
      (iteratedFDerivWithin ℝ n g V (L x)).compContinuousLinearMap (fun _=>L) :=
    L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn
      hW.uniqueDiffOn hxV le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hW.uniqueDiffOn hxAt hxW,
    iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn hgAt hxV] at hD
  have hshift : iteratedFDeriv ℝ n g (L x)=iteratedFDeriv ℝ n f (p,x) := by
    change iteratedFDeriv ℝ n (fun y : TubeAngularFieldPoint=>f (u+y)) (L x)=_
    rw [iteratedFDeriv_comp_add_left,hs]
  rw [←he,hD]
  exact (ContinuousMultilinearMap.norm_compContinuous_linearIsometry_le
    (iteratedFDeriv ℝ n g (L x)) (fun _=>tubeAngularFieldInsert)).trans_eq
      (congrArg norm hshift)

/-- Compact joint smoothness implies the author's ordinary field
control for every slice, without differentiating the parameters in
the eventual temporal operator. -/
theorem tube_angular_field_control_compact_dot
    {P X S : Set (ℝ×ℝ)} (hP : IsCompact P) (hX : IsCompact X)
    (hSX : S⊆X) {f : TubeAngularFieldPoint→ℝ}
    (hf : ∀ p∈P×ˢ X, ContDiffAt ℝ ∞ f p) :
    Control S (fun i : ↥P=>fun x=>f ((i:ℝ×ℝ),x)) := by
  refine ⟨fun i x hx=> (tube_angular_field_slice_jet_dot
    (hf _ ⟨i.property,hSX hx⟩)).1,?_⟩
  intro n
  have hcont : ContinuousOn (iteratedFDeriv ℝ n f) (P×ˢ X) :=
    fun p hp=>((hf p hp).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨D,hD⟩ := (hP.prod hX).exists_bound_of_continuousOn hcont
  exact ⟨|D|,abs_nonneg _,fun i x hx=>
    ((tube_angular_field_slice_jet_dot (hf _ ⟨i.property,hSX hx⟩)).2 n).trans
      ((hD _ ⟨i.property,hSX hx⟩).trans (le_abs_self _))⟩

def tubeAngularFieldA (p : TubeAngularFieldPoint) : ℝ :=
  p.1.1*Real.sqrt p.2.1*Real.sqrt p.2.2

def tubeAngularFieldCriticalAngle (flip : Bool) (A ν : ℝ) : ℝ :=
  if flip then tubeAngularCriticalPi A ν else tubeAngularCritical0 A ν

def tubeAngularFieldCriticalValue (flip : Bool) (p : TubeAngularFieldPoint) : ℝ :=
  tubeAngularPhase (tubeAngularFieldA p) p.1.2
    (tubeAngularFieldCriticalAngle flip (tubeAngularFieldA p) p.1.2)

def tubeAngularFieldMiddleValue (p : TubeAngularFieldPoint) : ℝ :=
  tubeAngularFieldA p*Real.cos p.1.2

def tubeTemporalCriticalPhase (flip : Bool) (g ν h t w : ℝ) : ℝ :=
  h*tubeAngularFieldCriticalValue flip ((g,ν),(t,w))

def tubeTemporalMiddlePhase (g θ h t w : ℝ) : ℝ :=
  h*tubeAngularFieldMiddleValue ((g,θ),(t,w))

theorem tube_angular_fieldA_smooth_dot {p : TubeAngularFieldPoint}
    (ht : 0<p.2.1) (hw : 0<p.2.2) :
    ContDiffAt ℝ ∞ tubeAngularFieldA p := by
  have hg : ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint=>y.1.1) p := by fun_prop
  have hu : ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint=>y.2.1) p := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint=>y.2.2) p := by fun_prop
  exact (hg.mul (hu.sqrt ht.ne')).mul (hv.sqrt hw.ne')

theorem tube_angular_critical_value_smooth_dot (flip : Bool) {p : TubeAngularFieldPoint}
    (ht : 0<p.2.1) (hw : 0<p.2.2) (hA : tubeAngularFieldA p≠0)
    (hν : |p.1.2/tubeAngularFieldA p|<1) :
    ContDiffAt ℝ ∞ (tubeAngularFieldCriticalValue flip) p := by
  have ha := tube_angular_fieldA_smooth_dot ht hw
  have hν' : ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint=>y.1.2) p := by fun_prop
  have hpair : ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint=>
      (tubeAngularFieldA y,y.1.2)) p := ha.prodMk hν'
  have hθ : ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint=>
      tubeAngularFieldCriticalAngle flip (tubeAngularFieldA y) y.1.2) p := by
    cases flip
    · exact (tubeAngularCritical0_smoothAt hA hν).comp p hpair
    · have hPi : ContDiffAt ℝ ∞
          (fun y : ℝ×ℝ => tubeAngularCriticalPi y.1 y.2)
          (tubeAngularFieldA p,p.1.2) :=
        tubeAngularCriticalPi_smoothAt hA hν
      have hComp := hPi.comp p hpair
      change ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint =>
        tubeAngularCriticalPi (tubeAngularFieldA y) y.1.2) p
      exact hComp
  unfold tubeAngularFieldCriticalValue tubeAngularPhase
  exact (ha.mul hθ.cos).sub (hν'.mul hθ)

theorem tube_angular_middle_value_smooth_dot {p : TubeAngularFieldPoint}
    (ht : 0<p.2.1) (hw : 0<p.2.2) :
    ContDiffAt ℝ ∞ tubeAngularFieldMiddleValue p := by
  have ht' : ContDiffAt ℝ ∞ (fun y : TubeAngularFieldPoint=>y.1.2) p := by fun_prop
  exact (tube_angular_fieldA_smooth_dot ht hw).mul ht'.cos

def tubeAngularSignedBand (g₀ G : ℝ) : Set ℝ :=
  Icc (-G) (-g₀) ∪ Icc g₀ G

theorem tube_angular_signed_band_compact_dot (g₀ G : ℝ) :
    IsCompact (tubeAngularSignedBand g₀ G) :=
  isCompact_Icc.union isCompact_Icc

theorem tube_angular_signed_band_lower_dot {g₀ G g : ℝ}
    (hg : g∈tubeAngularSignedBand g₀ G) : g₀≤|g| := by
  rcases hg with h|h
  · exact (show g₀≤ -g by linarith only [h.2]).trans (neg_le_abs g)
  · exact h.1.trans (le_abs_self g)

/-- The actual small-index condition is imposed on the entire
enlarged energy collar, not merely on its supported interior. -/
theorem tube_angular_critical_guard_dot
    {a b c d m g₀ G νmax : ℝ} {p : TubeAngularFieldPoint}
    (ha : 0<a-m) (hc : 0<c-m) (hg₀ : 0<g₀)
    (hνmax : νmax≤g₀*Real.sqrt (c-m)*Real.sqrt (a-m)/4)
    (hp : p∈(tubeAngularSignedBand g₀ G ×ˢ Icc 0 νmax)×ˢ
      (Icc (c-m) (d+m)×ˢ Icc (a-m) (b+m))) :
    0<p.2.1 ∧ 0<p.2.2 ∧ tubeAngularFieldA p≠0 ∧
      |p.1.2/tubeAngularFieldA p|≤1/4 := by
  have ht := hc.trans_le hp.2.1.1
  have hw := ha.trans_le hp.2.2.1
  have hg := tube_angular_signed_band_lower_dot hp.1.1
  have hA : g₀*Real.sqrt (c-m)*Real.sqrt (a-m)≤|tubeAngularFieldA p| := by
    rw [tubeAngularFieldA,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul
      (mul_le_mul hg (Real.sqrt_le_sqrt hp.2.1.1) (Real.sqrt_nonneg _)
        (abs_nonneg _))
      (Real.sqrt_le_sqrt hp.2.2.1) (Real.sqrt_nonneg _)
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hApos : 0 < |tubeAngularFieldA p| :=
    (show 0<g₀*Real.sqrt (c-m)*Real.sqrt (a-m) by positivity).trans_le hA
  refine ⟨ht,hw,abs_pos.mp hApos,?_⟩
  rw [abs_div,abs_of_nonneg hp.1.2.1]
  apply (div_le_iff₀ hApos).mpr
  linarith only [hp.1.2.2,hνmax,hA]

abbrev TubeAngularCriticalParam (g₀ G νmax : ℝ) :=
  Bool × ↥(tubeAngularSignedBand g₀ G ×ˢ Icc (0:ℝ) νmax)

abbrev TubeAngularMiddleParam (g₀ G : ℝ) :=
  ↥(tubeAngularSignedBand g₀ G ×ˢ Icc (0:ℝ) (2*Real.pi))

theorem tube_angular_critical_control_dot
    {a b c d m g₀ G νmax : ℝ}
    (ha : 0<a-m) (hc : 0<c-m) (hg₀ : 0<g₀)
    (hνmax : νmax≤g₀*Real.sqrt (c-m)*Real.sqrt (a-m)/4) :
    Control (fieldBox a b c d m) (fun i : TubeAngularCriticalParam g₀ G νmax=>
      fun x=>tubeAngularFieldCriticalValue i.1 ((i.2:ℝ×ℝ),x)) := by
  let P := tubeAngularSignedBand g₀ G ×ˢ Icc (0:ℝ) νmax
  let X := Icc (c-m) (d+m)×ˢ Icc (a-m) (b+m)
  have hP : IsCompact P := (tube_angular_signed_band_compact_dot _ _).prod isCompact_Icc
  have hX : IsCompact X := isCompact_Icc.prod isCompact_Icc
  have hOne (flip : Bool) : Control (fieldBox a b c d m)
      (fun i : ↥P=>fun x=>tubeAngularFieldCriticalValue flip ((i:ℝ×ℝ),x)) := by
    apply tube_angular_field_control_compact_dot hP hX fieldBox.closed
    intro p hp
    obtain ⟨ht,hw,hA,hν⟩ := tube_angular_critical_guard_dot ha hc hg₀ hνmax hp
    exact tube_angular_critical_value_smooth_dot flip ht hw hA (hν.trans_lt (by norm_num))
  refine ⟨fun i x hx=> (hOne i.1).smooth i.2 x hx,?_⟩
  intro n
  obtain ⟨D₀,hD₀,hb₀⟩ := (hOne false).bounds n
  obtain ⟨D₁,hD₁,hb₁⟩ := (hOne true).bounds n
  refine ⟨max D₀ D₁,hD₀.trans (le_max_left _ _),?_⟩
  rintro ⟨flip,i⟩ x hx
  cases flip
  · exact (hb₀ i x hx).trans (le_max_left _ _)
  · exact (hb₁ i x hx).trans (le_max_right _ _)

theorem tube_angular_middle_control_dot {a b c d m g₀ G : ℝ}
    (ha : 0<a-m) (hc : 0<c-m) :
    Control (fieldBox a b c d m) (fun i : TubeAngularMiddleParam g₀ G=>
      fun x=>tubeAngularFieldMiddleValue ((i:ℝ×ℝ),x)) := by
  apply tube_angular_field_control_compact_dot
    ((tube_angular_signed_band_compact_dot _ _).prod isCompact_Icc)
    (isCompact_Icc.prod isCompact_Icc) fieldBox.closed
  intro p hp
  exact tube_angular_middle_value_smooth_dot
    (hc.trans_le hp.2.1.1) (ha.trans_le hp.2.2.1)

/-- Smallness of a constant-in-energy phase multiplier directly
gives the exact author SmallField record, with a constant uniform
in every reindexed family. -/
theorem tube_angular_smallField_scale_dot {ι : Type}
    {a b c d m ε : ℝ} {ψ : ι→ℝ→ℝ→ℝ}
    (hC : Control (fieldBox a b c d m) (fun i=>Function.uncurry (ψ i)))
    (hε : 0<ε) :
    ∃ s : ℝ, 0<s ∧ s≤1 ∧
      ∀ (κ : Type) (j : κ→ι) (h : κ→ℝ), (∀ i, 0≤h i ∧ h i≤s) →
        SmallField a b c d m (fun i t w=>h i*ψ (j i) t w) ε := by
  obtain ⟨C,hC1,hC2⟩ := hC.up 2
  have hCpos : 0<C := zero_lt_one.trans_le hC1
  let s := min 1 (ε/C)
  have hs : 0<s := lt_min one_pos (div_pos hε hCpos)
  have hs1 : s≤1 := min_le_left _ _
  refine ⟨s,hs,hs1,?_⟩
  intro κ j h hh
  have hconst : Control (fieldBox a b c d m) (fun i (_ : ℝ×ℝ)=>h i) :=
    Control.const _ zero_le_one (fun i=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hh i).1]
      exact (hh i).2.trans hs1)
  refine ⟨hconst.mul (hC.pre j),?_⟩
  intro i n hn x hx
  have he : Function.uncurry (fun t w=>h i*ψ (j i) t w)=
      h i • Function.uncurry (ψ (j i)) := rfl
  rw [he,iteratedFDeriv_const_smul_apply ((hC.smooth (j i) x hx).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (hh i).1]
  calc
    _≤h i*C := mul_le_mul_of_nonneg_left (hC2 n hn (j i) x hx) (hh i).1
    _≤(ε/C)*C := mul_le_mul_of_nonneg_right
      ((hh i).2.trans (min_le_right _ _)) hCpos.le
    _=ε := div_mul_cancel₀ _ hCpos.ne'

theorem tube_temporal_critical_smallField_dot
    {a b c d m ε g₀ G νmax : ℝ}
    (ha : 0<a-m) (hc : 0<c-m) (hg₀ : 0<g₀)
    (hνmax : νmax≤g₀*Real.sqrt (c-m)*Real.sqrt (a-m)/4)
    (hε : 0<ε) :
    ∃ s : ℝ, 0<s ∧ s≤1 ∧
      ∀ (ι : Type) (flip : ι→Bool) (g ν h : ι→ℝ),
        (∀ i, g i∈tubeAngularSignedBand g₀ G) →
        (∀ i, ν i∈Icc (0:ℝ) νmax) →
        (∀ i, 0≤h i ∧ h i≤s) →
        SmallField a b c d m
          (fun i t w=>tubeTemporalCriticalPhase (flip i) (g i) (ν i) (h i) t w) ε := by
  obtain ⟨s,hs,hs1,hfield⟩ := tube_angular_smallField_scale_dot
    (ψ:=fun i : TubeAngularCriticalParam g₀ G νmax=>fun t w=>
      tubeAngularFieldCriticalValue i.1 ((i.2:ℝ×ℝ),(t,w)))
    (tube_angular_critical_control_dot ha hc hg₀ hνmax) hε
  refine ⟨s,hs,hs1,?_⟩
  intro ι flip g ν h hg hν hh
  exact hfield ι (fun i=>(flip i,⟨(g i,ν i),⟨hg i,hν i⟩⟩)) h hh

theorem tube_temporal_middle_smallField_dot
    {a b c d m ε g₀ G : ℝ}
    (ha : 0<a-m) (hc : 0<c-m) (hε : 0<ε) :
    ∃ s : ℝ, 0<s ∧ s≤1 ∧
      ∀ (ι : Type) (g θ h : ι→ℝ),
        (∀ i, g i∈tubeAngularSignedBand g₀ G) →
        (∀ i, θ i∈Icc (0:ℝ) (2*Real.pi)) →
        (∀ i, 0≤h i ∧ h i≤s) →
        SmallField a b c d m
          (fun i t w=>tubeTemporalMiddlePhase (g i) (θ i) (h i) t w) ε := by
  obtain ⟨s,hs,hs1,hfield⟩ := tube_angular_smallField_scale_dot
    (ψ:=fun i : TubeAngularMiddleParam g₀ G=>fun t w=>
      tubeAngularFieldMiddleValue ((i:ℝ×ℝ),(t,w)))
    (tube_angular_middle_control_dot (g₀:=g₀) (G:=G) ha hc) hε
  refine ⟨s,hs,hs1,?_⟩
  intro ι g θ h hg hθ hh
  exact hfield ι (fun i=>⟨(g i,θ i),⟨hg i,hθ i⟩⟩) h hh

/-- Pull the actual TimeData family back to all angular and dyadic
parameters. The time and field records then have the SAME index. -/
theorem tube_temporal_TimeData_pre_dot {ι κ : Type}
    {a b c d z₀ z₁ r μ A : ℝ} {s : Setup a b c d z₀ z₁ r μ A}
    {ρ : ι→ℝ} {α γ : ι→ℝ→ℝ}
    (h : TimeData s ρ α γ) (j : κ→ι) :
    TimeData s (ρ ∘ j) (α ∘ j) (γ ∘ j) :=
  ⟨h.alpha.pre j,h.gamma.pre j,fun i=>h.pos (j i),fun i=>h.le (j i),
    fun i z hz=>h.slopeA (j i) z hz,fun i z hz=>h.slopeC (j i) z hz,
    fun i z hz=>h.valueA (j i) z hz,fun i z hz=>h.boundC (j i) z hz,
    fun i z hz=>h.curveC (j i) z hz⟩

theorem tube_temporal_Curve_pre_dot {ι κ : Type}
    {z₀ z₁ r η : ℝ} {ρ : ι→ℝ} {α : ι→ℝ→ℝ}
    (h : Curve z₀ z₁ r ρ α η) (j : κ→ι) :
    Curve z₀ z₁ r (ρ ∘ j) (α ∘ j) η :=
  fun i z hz=>h (j i) z hz

#print axioms tubeAngularFieldInsert_apply_dot
#print axioms tubeAngularFieldInsert_shift_dot
#print axioms tube_angular_field_slice_jet_dot
#print axioms tube_angular_field_control_compact_dot
#print axioms tube_angular_fieldA_smooth_dot
#print axioms tube_angular_critical_value_smooth_dot
#print axioms tube_angular_middle_value_smooth_dot
#print axioms tube_angular_signed_band_compact_dot
#print axioms tube_angular_signed_band_lower_dot
#print axioms tube_angular_critical_guard_dot
#print axioms tube_angular_critical_control_dot
#print axioms tube_angular_middle_control_dot
#print axioms tube_angular_smallField_scale_dot
#print axioms tube_temporal_critical_smallField_dot
#print axioms tube_temporal_middle_smallField_dot
#print axioms tube_temporal_TimeData_pre_dot
#print axioms tube_temporal_Curve_pre_dot

end Wigner.Opposing.Tube
end
