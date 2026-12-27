module
public import WignerOpposingTubeAngularPhaseGeometryDot
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! The actual periodic critical-root partition of the angular phase
of §6.5. The fixed cutoffs are smooth functions of the squared
half-angle distance. There is no gap between the small Morse patches
and their nonstationary complement, even across the zero seam.
The shifted interval puts both critical patches strictly inside it.
The outer patch radius is only 1/8, leaving a strict margin inside
the existing |u| < 1/4 Morse chart. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real Set MeasureTheory Function
open scoped ContDiff Interval

def tubeAngularHalfDistSqDot (c θ : ℝ) : ℝ :=
  Real.sin ((θ-c)/2)^2

def tubeAngularPartitionInnerDot : ℝ := Real.sin (1/32)^2
def tubeAngularPartitionOuterDot : ℝ := Real.sin (1/16)^2

theorem tube_angular_partition_sin_bounds_dot :
    0 < Real.sin (1/32) ∧
    Real.sin (1/32) < Real.sin (1/16) ∧
    Real.sin (1/16) < 1/2 := by
  have hp := Real.two_le_pi
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith), ?_, ?_⟩
  · apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  · linarith [Real.sin_le (show (0:ℝ) ≤ 1/16 by norm_num)]

theorem tube_angular_partition_inner_outer_dot :
    0 < tubeAngularPartitionInnerDot ∧
      tubeAngularPartitionInnerDot < tubeAngularPartitionOuterDot := by
  obtain ⟨hs, hlt, _⟩ := tube_angular_partition_sin_bounds_dot
  unfold tubeAngularPartitionInnerDot tubeAngularPartitionOuterDot
  constructor
  · positivity
  · exact (sq_lt_sq₀ hs.le (hs.trans hlt).le).2 hlt

def tubeAngularPatchDot (c θ : ℝ) : ℝ :=
  Real.smoothTransition
    ((tubeAngularPartitionOuterDot-tubeAngularHalfDistSqDot c θ)/
      (tubeAngularPartitionOuterDot-tubeAngularPartitionInnerDot))

theorem tube_angular_patch_range_dot (c θ:ℝ) :
    0 ≤ tubeAngularPatchDot c θ ∧ tubeAngularPatchDot c θ ≤ 1 := by
  unfold tubeAngularPatchDot
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem tube_angular_patch_one_dot {c θ:ℝ}
    (h : tubeAngularHalfDistSqDot c θ ≤ tubeAngularPartitionInnerDot) :
    tubeAngularPatchDot c θ = 1 := by
  have hd := sub_pos.mpr tube_angular_partition_inner_outer_dot.2
  unfold tubeAngularPatchDot
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ hd).2
  linarith

theorem tube_angular_patch_zero_dot {c θ:ℝ}
    (h : tubeAngularPartitionOuterDot ≤ tubeAngularHalfDistSqDot c θ) :
    tubeAngularPatchDot c θ = 0 := by
  have hd := sub_pos.mpr tube_angular_partition_inner_outer_dot.2
  unfold tubeAngularPatchDot
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) hd.le)

theorem tube_angular_patch_smooth_dot :
    ContDiff ℝ ∞ (fun p:ℝ×ℝ => tubeAngularPatchDot p.1 p.2) := by
  unfold tubeAngularPatchDot tubeAngularHalfDistSqDot
  apply Real.smoothTransition.contDiff.comp
  exact (show ContDiff ℝ ∞
    (fun p:ℝ×ℝ => tubeAngularPartitionOuterDot-Real.sin ((p.2-p.1)/2)^2) from
      by fun_prop).div_const _

theorem tube_angular_patch_periodic_dot (c:ℝ) :
    Function.Periodic (tubeAngularPatchDot c) (2*Real.pi) := by
  intro θ
  unfold tubeAngularPatchDot tubeAngularHalfDistSqDot
  rw [show (θ+2*Real.pi-c)/2=(θ-c)/2+Real.pi by ring,
    Real.sin_add_pi, neg_sq]

/-- The two critical centers are separated with enough margin for the
fixed shifted circle interval, including both signs of A. -/
theorem tube_angular_centers_shifted_dot {A ν : ℝ} (hν : |ν/A| ≤ 1/4) :
    tubeAngularCritical0 A ν ∈ Icc (-(Real.pi/6)) (Real.pi/6) ∧
      tubeAngularCriticalPi A ν ∈ Icc (5*Real.pi/6) (7*Real.pi/6) := by
  have h : |-ν/A| ≤ 1/4 := by simpa [neg_div] using hν
  have hi : Real.arcsin (1/2) = Real.pi/6 := by
    rw [← Real.sin_pi_div_six]
    apply Real.arcsin_sin <;> linarith [Real.pi_pos]
  have hn : Real.arcsin (-(1/2)) = -(Real.pi/6) := by
    rw [Real.arcsin_neg, hi]
  have hl : -(Real.pi/6) ≤ tubeAngularCritical0 A ν := by
    unfold tubeAngularCritical0
    rw [← hn]
    apply Real.arcsin_le_arcsin
    linarith [(abs_le.mp h).1]
  have hu : tubeAngularCritical0 A ν ≤ Real.pi/6 := by
    unfold tubeAngularCritical0
    rw [← hi]
    apply Real.arcsin_le_arcsin
    linarith [(abs_le.mp h).2]
  exact ⟨⟨hl,hu⟩, ⟨by unfold tubeAngularCriticalPi; linarith,
    by unfold tubeAngularCriticalPi; linarith⟩⟩

/-- Exact half-angle factorization of the derivative, valid on
the whole circle, rather than only where |sin θ| ≥ 1/2. -/
theorem tube_angular_phaseD_half_angle_dot {A ν θ:ℝ}
    (hA:A≠0) (hν:|ν/A|≤1/4) :
    |tubeAngularPhaseD A ν θ| =
      2* |A| * |Real.sin ((θ-tubeAngularCritical0 A ν)/2)| * 
        |Real.sin ((θ-tubeAngularCriticalPi A ν)/2)| := by
  let c := tubeAngularCritical0 A ν
  let d := tubeAngularCriticalPi A ν
  have hc : -A*Real.sin c-ν=0 :=
    tubeAngularCritical0_stationary hA hν
  have hd : d=Real.pi-c := rfl
  have he : tubeAngularPhaseD A ν θ = -A*(Real.sin θ-Real.sin c) := by
    unfold tubeAngularPhaseD
    linarith only [hc]
  have hcos : Real.cos ((θ+c)/2) = -Real.sin ((θ-d)/2) := by
    rw [hd, show (θ-(Real.pi-c))/2=(θ+c)/2-Real.pi/2 by ring,
      Real.sin_sub_pi_div_two, neg_neg]
  change |tubeAngularPhaseD A ν θ| =
    2* |A| * |Real.sin ((θ-c)/2)| * |Real.sin ((θ-d)/2)|
  rw [he, Real.sin_sub_sin, hcos]
  simp only [abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  ring

/-- On the shifted interval there is no other representative of a
small squared-half-sine arc. The cutoff support is inside radius 1/8. -/
theorem tube_angular_shifted_half_distance_guard_dot {c θ:ℝ}
    (hc:c∈Icc (-(Real.pi/6)) (7*Real.pi/6))
    (hθ:θ∈Icc (-(Real.pi/2)) (3*Real.pi/2))
    (hs:tubeAngularHalfDistSqDot c θ ≤ tubeAngularPartitionOuterDot) :
    |θ-c|≤1/8 := by
  have hp:=Real.two_le_pi
  let t:=|(θ-c)/2|
  have ht0:0≤t:=abs_nonneg _
  have ht:t≤5*Real.pi/6:=by
    unfold t
    exact abs_le.mpr ⟨by linarith [hθ.1,hc.2],by linarith [hθ.2,hc.1]⟩
  have htπ:t≤Real.pi:=by linarith
  have hsinpos : 0<Real.sin (1/16) :=
    tube_angular_partition_sin_bounds_dot.1.trans
      tube_angular_partition_sin_bounds_dot.2.1
  have hsin : |Real.sin ((θ-c)/2)|≤Real.sin (1/16) := by
    apply (sq_le_sq₀ (abs_nonneg _) hsinpos.le).1
    rw [sq_abs]
    exact hs
  have hs' : Real.sin t≤Real.sin (1/16) := by
    rwa [Real.abs_sin_eq_sin_abs_of_abs_le_pi htπ] at hsin
  have hsmall : t≤1/16 := by
    by_contra! hn
    by_cases hm:t≤Real.pi/2
    · exact (not_lt_of_ge hs')
        (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hm hn)
    · have hleft : Real.pi/6≤Real.pi-t:=by linarith
      have hright : Real.pi-t≤Real.pi/2:=by linarith
      have hge:= Real.sin_le_sin_of_le_of_le_pi_div_two
        (show -(Real.pi/2)≤Real.pi/6 by linarith) hright hleft
      rw [Real.sin_pi_sub, Real.sin_pi_div_six] at hge
      linarith [tube_angular_partition_sin_bounds_dot.2.2]
  unfold t at hsmall
  rw [abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)] at hsmall
  linarith

def tubeAngularMask0Dot (A ν θ:ℝ):ℝ :=
  tubeAngularPatchDot (tubeAngularCritical0 A ν) θ
def tubeAngularMaskPiDot (A ν θ:ℝ):ℝ :=
  (1-tubeAngularMask0Dot A ν θ)*
    tubeAngularPatchDot (tubeAngularCriticalPi A ν) θ
def tubeAngularMaskRestDot (A ν θ:ℝ):ℝ :=
  (1-tubeAngularMask0Dot A ν θ)*
    (1-tubeAngularPatchDot (tubeAngularCriticalPi A ν) θ)

theorem tube_angular_partition_sum_dot (A ν θ:ℝ) :
    tubeAngularMask0Dot A ν θ+tubeAngularMaskPiDot A ν θ+
      tubeAngularMaskRestDot A ν θ=1 := by
  unfold tubeAngularMaskPiDot tubeAngularMaskRestDot
  ring

theorem tube_angular_partition_range_dot (A ν θ:ℝ) :
    tubeAngularMask0Dot A ν θ∈Icc (0:ℝ) 1 ∧
    tubeAngularMaskPiDot A ν θ∈Icc (0:ℝ) 1 ∧
    tubeAngularMaskRestDot A ν θ∈Icc (0:ℝ) 1 := by
  have h0:=tube_angular_patch_range_dot (tubeAngularCritical0 A ν) θ
  have hp:=tube_angular_patch_range_dot (tubeAngularCriticalPi A ν) θ
  change 0≤tubeAngularMask0Dot A ν θ ∧ tubeAngularMask0Dot A ν θ≤1 at h0
  unfold tubeAngularMaskPiDot tubeAngularMaskRestDot
  refine ⟨h0,⟨mul_nonneg (sub_nonneg.mpr h0.2) hp.1,?_⟩,
    ⟨mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr hp.2),?_⟩⟩
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr h0.2) hp.2).trans (by linarith [h0.1])
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr h0.2) (by linarith [hp.1])).trans
      (by linarith [h0.1])

theorem tube_angular_partition_smoothAt_dot {A ν θ:ℝ}
    (hA:A≠0) (hν:|ν/A|<1) :
    ContDiffAt ℝ ∞ (fun p:(ℝ×ℝ)×ℝ => tubeAngularMask0Dot p.1.1 p.1.2 p.2) ((A,ν),θ) ∧
    ContDiffAt ℝ ∞ (fun p:(ℝ×ℝ)×ℝ => tubeAngularMaskPiDot p.1.1 p.1.2 p.2) ((A,ν),θ) ∧
    ContDiffAt ℝ ∞ (fun p:(ℝ×ℝ)×ℝ => tubeAngularMaskRestDot p.1.1 p.1.2 p.2) ((A,ν),θ) := by
  have hc := (tubeAngularCritical0_smoothAt hA hν).comp ((A,ν),θ) contDiffAt_fst
  have hd := (tubeAngularCriticalPi_smoothAt hA hν).comp ((A,ν),θ) contDiffAt_fst
  have h0 := tube_angular_patch_smooth_dot.contDiffAt.comp ((A,ν),θ)
    (hc.prodMk contDiffAt_snd)
  have hp := tube_angular_patch_smooth_dot.contDiffAt.comp ((A,ν),θ)
    (hd.prodMk contDiffAt_snd)
  change ContDiffAt ℝ ∞
    (fun p:(ℝ×ℝ)×ℝ => tubeAngularMask0Dot p.1.1 p.1.2 p.2) ((A,ν),θ) at h0
  unfold tubeAngularMaskPiDot tubeAngularMaskRestDot
  exact ⟨h0,(contDiffAt_const.sub h0).mul hp,
    (contDiffAt_const.sub h0).mul (contDiffAt_const.sub hp)⟩

theorem tube_angular_partition_periodic_dot (A ν:ℝ) :
    Function.Periodic (tubeAngularMask0Dot A ν) (2*Real.pi) ∧
    Function.Periodic (tubeAngularMaskPiDot A ν) (2*Real.pi) ∧
    Function.Periodic (tubeAngularMaskRestDot A ν) (2*Real.pi) := by
  have h0:=tube_angular_patch_periodic_dot (tubeAngularCritical0 A ν)
  have hp:=tube_angular_patch_periodic_dot (tubeAngularCriticalPi A ν)
  refine ⟨h0,?_,?_⟩
  · intro θ
    unfold tubeAngularMaskPiDot tubeAngularMask0Dot
    rw [h0 θ,hp θ]
  · intro θ
    unfold tubeAngularMaskRestDot tubeAngularMask0Dot
    rw [h0 θ,hp θ]

theorem tube_angular_partition_critical_support_dot {A ν θ:ℝ}
    (hν:|ν/A|≤1/4)
    (hθ:θ∈Icc (-(Real.pi/2)) (3*Real.pi/2)) :
    (tubeAngularMask0Dot A ν θ≠0 →
      |θ-tubeAngularCritical0 A ν|≤1/8) ∧
    (tubeAngularMaskPiDot A ν θ≠0 →
      |θ-tubeAngularCriticalPi A ν|≤1/8) := by
  have hc:=tube_angular_centers_shifted_dot hν
  have hp:=Real.pi_pos
  constructor
  · intro hn
    have hsmall : tubeAngularHalfDistSqDot (tubeAngularCritical0 A ν) θ≤
        tubeAngularPartitionOuterDot := by
      by_contra! h
      exact hn (tube_angular_patch_zero_dot h.le)
    apply tube_angular_shifted_half_distance_guard_dot _ hθ hsmall
    exact ⟨hc.1.1,by linarith [hc.1.2]⟩
  · intro hn
    have hnp : tubeAngularPatchDot (tubeAngularCriticalPi A ν) θ≠0 :=
      fun hz => hn (by simp [tubeAngularMaskPiDot,hz])
    have hsmall : tubeAngularHalfDistSqDot (tubeAngularCriticalPi A ν) θ≤
        tubeAngularPartitionOuterDot := by
      by_contra! h
      exact hnp (tube_angular_patch_zero_dot h.le)
    apply tube_angular_shifted_half_distance_guard_dot _ hθ hsmall
    exact ⟨by linarith [hc.2.1],hc.2.2⟩

/-- Both inner plateaux are excluded by the literal remainder mask.
The derivative is bounded away from zero on its entire support. -/
theorem tube_angular_partition_rest_deriv_dot {A ν θ:ℝ}
    (hA:A≠0) (hν:|ν/A|≤1/4) (hrest:tubeAngularMaskRestDot A ν θ≠0) :
    2* |A| * tubeAngularPartitionInnerDot≤ |tubeAngularPhaseD A ν θ| := by
  have hz0 : tubeAngularMask0Dot A ν θ≠1 := fun h =>
    hrest (by simp [tubeAngularMaskRestDot,h])
  have hzπ : tubeAngularPatchDot (tubeAngularCriticalPi A ν) θ≠1 := fun h =>
    hrest (by simp [tubeAngularMaskRestDot,h])
  have h0 : tubeAngularPartitionInnerDot≤
      tubeAngularHalfDistSqDot (tubeAngularCritical0 A ν) θ := by
    by_contra! h
    exact hz0 (tube_angular_patch_one_dot h.le)
  have hp : tubeAngularPartitionInnerDot≤
      tubeAngularHalfDistSqDot (tubeAngularCriticalPi A ν) θ := by
    by_contra! h
    exact hzπ (tube_angular_patch_one_dot h.le)
  have hs:=tube_angular_partition_sin_bounds_dot.1
  have h0' : Real.sin (1/32)≤ |Real.sin ((θ-tubeAngularCritical0 A ν)/2)| := by
    apply (sq_le_sq₀ hs.le (abs_nonneg _)).1
    rw [sq_abs]
    exact h0
  have hp' : Real.sin (1/32)≤ |Real.sin ((θ-tubeAngularCriticalPi A ν)/2)| := by
    apply (sq_le_sq₀ hs.le (abs_nonneg _)).1
    rw [sq_abs]
    exact hp
  rw [tube_angular_phaseD_half_angle_dot hA hν]
  unfold tubeAngularPartitionInnerDot
  calc
    _ = (2* |A|)*(Real.sin (1/32)*Real.sin (1/32)) := by ring
    _ ≤ (2* |A|)*(|Real.sin ((θ-tubeAngularCritical0 A ν)/2)| * 
        |Real.sin ((θ-tubeAngularCriticalPi A ν)/2)|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h0' hp' hs.le (abs_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The original complex exponential is periodic even though its
normalized real phase is not. The actual Fourier index is an integer. -/
theorem tube_angular_phase_exp_periodic_dot (A κ:ℝ) (hκ:κ≠0) (n:ℕ) :
    Function.Periodic
      (fun θ:ℝ => Complex.exp (((κ*tubeAngularPhase A ((n:ℝ)/κ) θ:ℝ):ℂ)*Complex.I))
      (2*Real.pi) := by
  intro θ
  have he : κ*tubeAngularPhase A ((n:ℝ)/κ) (θ+2*Real.pi)=
      κ*tubeAngularPhase A ((n:ℝ)/κ) θ-(n:ℝ)*(2*Real.pi) := by
    unfold tubeAngularPhase
    rw [Real.cos_add_two_pi]
    field_simp [hκ]
    ring
  change Complex.exp (((κ*tubeAngularPhase A ((n:ℝ)/κ) (θ+2*Real.pi):ℝ):ℂ)*Complex.I)=
    Complex.exp (((κ*tubeAngularPhase A ((n:ℝ)/κ) θ:ℝ):ℂ)*Complex.I)
  rw [he]
  have hC :
      (((κ*tubeAngularPhase A ((n:ℝ)/κ) θ-(n:ℝ)*(2*Real.pi):ℝ):ℂ)*Complex.I)=
        (((κ*tubeAngularPhase A ((n:ℝ)/κ) θ:ℝ):ℂ)*Complex.I)+
          (-((n:ℂ)*(2*(Real.pi:ℂ)*Complex.I))) := by
    push_cast
    ring
  rw [hC,Complex.exp_add,Complex.exp_neg,Complex.exp_nat_mul_two_pi_mul_I,inv_one,mul_one]

/-- Shift the entire actual circle integral first, then split the
three ways. This exact identity does not add or discard seam arcs. -/
theorem tube_angular_partition_integral_shift_dot (A ν:ℝ) {F:ℝ→ℂ}
    (hF:Continuous F) (hPer:Function.Periodic F (2*Real.pi)) :
    (∫ θ in 0..2*Real.pi,F θ) =
      (∫ θ in (-(Real.pi/2))..3*Real.pi/2,(tubeAngularMask0Dot A ν θ:ℂ)*F θ)+
      (∫ θ in (-(Real.pi/2))..3*Real.pi/2,(tubeAngularMaskPiDot A ν θ:ℂ)*F θ)+
      (∫ θ in (-(Real.pi/2))..3*Real.pi/2,(tubeAngularMaskRestDot A ν θ:ℂ)*F θ) := by
  let l:= -(Real.pi/2)
  let u:=3*Real.pi/2
  let f0:=fun θ:ℝ=>(tubeAngularMask0Dot A ν θ:ℂ)*F θ
  let fp:=fun θ:ℝ=>(tubeAngularMaskPiDot A ν θ:ℂ)*F θ
  let fr:=fun θ:ℝ=>(tubeAngularMaskRestDot A ν θ:ℂ)*F θ
  have hSh:=hPer.intervalIntegral_add_eq 0 l
  rw [zero_add,show l+2*Real.pi=u by dsimp [l,u];ring] at hSh
  have hc0 : Continuous (tubeAngularMask0Dot A ν) :=
    (tube_angular_patch_smooth_dot.comp
      (show ContDiff ℝ ∞ (fun θ:ℝ=>(tubeAngularCritical0 A ν,θ)) by fun_prop)).continuous
  have hcp : Continuous (tubeAngularPatchDot (tubeAngularCriticalPi A ν)) :=
    (tube_angular_patch_smooth_dot.comp
      (show ContDiff ℝ ∞ (fun θ:ℝ=>(tubeAngularCriticalPi A ν,θ)) by fun_prop)).continuous
  have h0 : Continuous f0 :=
    (Complex.ofRealCLM.continuous.comp hc0).mul hF
  have h1 : Continuous fp := by
    unfold fp tubeAngularMaskPiDot
    exact (Complex.ofRealCLM.continuous.comp ((continuous_const.sub hc0).mul hcp)).mul hF
  have h2 : Continuous fr := by
    unfold fr tubeAngularMaskRestDot
    exact (Complex.ofRealCLM.continuous.comp ((continuous_const.sub hc0).mul
      (continuous_const.sub hcp))).mul hF
  have he (θ:ℝ) : F θ=f0 θ+fp θ+fr θ := by
    have h:=congrArg (fun x:ℝ=>(x:ℂ)) (tube_angular_partition_sum_dot A ν θ)
    push_cast at h
    unfold f0 fp fr
    calc
      _ = ((1:ℂ)*F θ) := by ring
      _ = _ := by rw [←h]; ring
  change (∫ θ in 0..2*Real.pi,F θ)=
    (∫ θ in l..u,f0 θ)+(∫ θ in l..u,fp θ)+(∫ θ in l..u,fr θ)
  calc
    _ = ∫ θ in l..u,F θ := hSh
    _ = ∫ θ in l..u,f0 θ+fp θ+fr θ :=
      intervalIntegral.integral_congr (fun θ _=>he θ)
    _ = (∫ θ in l..u,f0 θ+fp θ)+(∫ θ in l..u,fr θ) :=
      intervalIntegral.integral_add
        (show IntervalIntegrable (fun θ=>f0 θ+fp θ) volume l u from (h0.add h1).intervalIntegrable l u)
        (h2.intervalIntegrable l u)
    _ = _ := by
      congr 1
      exact intervalIntegral.integral_add (h0.intervalIntegrable l u) (h1.intervalIntegrable l u)

/-- Exact periodicity of the physical integrand including its
integer angular phase. The actual remaining (fixed-g) radial
factors can be pulled outside this equality by the caller. -/
theorem tube_angular_actual_integrand_periodic_dot (A κ:ℝ) (hκ:κ≠0) (n:ℕ)
    {H:ℝ→ℂ} (hH:Function.Periodic H (2*Real.pi)) :
    Function.Periodic
      (fun θ:ℝ=>H θ*Complex.exp (((κ*tubeAngularPhase A ((n:ℝ)/κ) θ:ℝ):ℂ)*Complex.I))
      (2*Real.pi) := by
  intro θ
  change H (θ+2*Real.pi)*Complex.exp (((κ*tubeAngularPhase A ((n:ℝ)/κ) (θ+2*Real.pi):ℝ):ℂ)*Complex.I)=
    H θ*Complex.exp (((κ*tubeAngularPhase A ((n:ℝ)/κ) θ:ℝ):ℂ)*Complex.I)
  rw [hH θ]
  exact congrArg (H θ * ·) (tube_angular_phase_exp_periodic_dot A κ hκ n θ)


/-- Both closed Morse collars are contained in the shifted interval.
The support radius 1/8 is strictly smaller than the collar radius 1/4. -/
theorem tube_angular_critical_collars_in_shifted_dot {A ν:ℝ} (hν:|ν/A|≤1/4) :
    ((-(Real.pi/2)≤tubeAngularCritical0 A ν-1/4) ∧
      (tubeAngularCritical0 A ν+1/4≤3*Real.pi/2)) ∧
    ((-(Real.pi/2)≤tubeAngularCriticalPi A ν-1/4) ∧
      (tubeAngularCriticalPi A ν+1/4≤3*Real.pi/2)) := by
  obtain ⟨⟨hc0l,hc0u⟩,⟨hcπl,hcπu⟩⟩:=tube_angular_centers_shifted_dot hν
  have hp:=Real.two_le_pi
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Exact restriction of a critical branch integral to a closed
Morse collar. No derivative or asymptotic estimate is used. -/
theorem tube_angular_integral_restrict_collar_dot {F:ℝ→ℂ} (hF:Continuous F)
    {l u c:ℝ} (hl:l≤c-1/4) (hu:c+1/4≤u)
    (hS:∀ θ∈Icc l u,F θ≠0→|θ-c|≤1/8) :
    (∫ θ in l..u,F θ) = ∫ θ in c-1/4..c+1/4,F θ := by
  have hm:c-1/4≤c+1/4:=by linarith
  have hL : (∫ θ in l..c-1/4,F θ)=0 := by
    calc
      _ = ∫ θ in l..c-1/4,(0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le hl] at hθ
        by_contra hn
        have hh:=hS θ ⟨hθ.1,hθ.2.trans (hm.trans hu)⟩ hn
        linarith [(abs_le.mp hh).1,hθ.2]
      _ = _ := by simp
  have hR : (∫ θ in c+1/4..u,F θ)=0 := by
    calc
      _ = ∫ θ in c+1/4..u,(0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le hu] at hθ
        by_contra hn
        have hh:=hS θ ⟨hl.trans (hm.trans hθ.1),hθ.2⟩ hn
        linarith [(abs_le.mp hh).2,hθ.1]
      _ = _ := by simp
  have h:=intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ:=volume) l (c-1/4)) (hF.intervalIntegrable (μ:=volume) (c-1/4) (c+1/4))
  have h':=intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ:=volume) l (c+1/4)) (hF.intervalIntegrable (μ:=volume) (c+1/4) u)
  rw [hL,zero_add] at h
  rw [←h,hR,add_zero] at h'
  exact h'.symm

/-- Original full-circle integral, exact critical local collars and
the complete nonstationary remainder. The same Fourier index is used
in both critical values and in the original periodic integrand. -/
theorem tube_angular_partition_local_integrals_dot {A ν:ℝ} (hν:|ν/A|≤1/4)
    {F:ℝ→ℂ} (hF:Continuous F) (hPer:Function.Periodic F (2*Real.pi)) :
    let c0:=tubeAngularCritical0 A ν
    let cπ:=tubeAngularCriticalPi A ν
    (∫ θ in 0..2*Real.pi,F θ) =
      (∫ θ in c0-1/4..c0+1/4,(tubeAngularMask0Dot A ν θ:ℂ)*F θ)+
      (∫ θ in cπ-1/4..cπ+1/4,(tubeAngularMaskPiDot A ν θ:ℂ)*F θ)+
      (∫ θ in (-(Real.pi/2))..3*Real.pi/2,(tubeAngularMaskRestDot A ν θ:ℂ)*F θ) := by
  intro c0 cπ
  let f0:=fun θ:ℝ=>(tubeAngularMask0Dot A ν θ:ℂ)*F θ
  let fp:=fun θ:ℝ=>(tubeAngularMaskPiDot A ν θ:ℂ)*F θ
  have hc0 : Continuous (tubeAngularMask0Dot A ν) :=
    (tube_angular_patch_smooth_dot.comp
      (show ContDiff ℝ ∞ (fun θ:ℝ=>(c0,θ)) by fun_prop)).continuous
  have hcp : Continuous (tubeAngularPatchDot cπ) :=
    (tube_angular_patch_smooth_dot.comp
      (show ContDiff ℝ ∞ (fun θ:ℝ=>(cπ,θ)) by fun_prop)).continuous
  have h0 : Continuous f0 :=
    (Complex.ofRealCLM.continuous.comp hc0).mul hF
  have h1 : Continuous fp := by
    unfold fp tubeAngularMaskPiDot
    exact (Complex.ofRealCLM.continuous.comp ((continuous_const.sub hc0).mul hcp)).mul hF
  obtain ⟨⟨h0l,h0u⟩,⟨hπl,hπu⟩⟩:=tube_angular_critical_collars_in_shifted_dot hν
  have he0:=tube_angular_integral_restrict_collar_dot h0 h0l h0u
    (fun θ hθ hn=> (tube_angular_partition_critical_support_dot hν hθ).1
      (fun hz=> hn (by simp [f0,hz])))
  have heπ:=tube_angular_integral_restrict_collar_dot h1 hπl hπu
    (fun θ hθ hn=> (tube_angular_partition_critical_support_dot hν hθ).2
      (fun hz=> hn (by simp [fp,hz])))
  calc
    _ = (∫ θ in (-(Real.pi/2))..3*Real.pi/2,f0 θ)+
        (∫ θ in (-(Real.pi/2))..3*Real.pi/2,fp θ)+
        (∫ θ in (-(Real.pi/2))..3*Real.pi/2,(tubeAngularMaskRestDot A ν θ:ℂ)*F θ) :=
      tube_angular_partition_integral_shift_dot A ν hF hPer
    _ = _ := by rw [he0,heπ]

#print axioms tube_angular_critical_collars_in_shifted_dot
#print axioms tube_angular_integral_restrict_collar_dot
#print axioms tube_angular_partition_local_integrals_dot
#print axioms tube_angular_partition_sin_bounds_dot
#print axioms tube_angular_partition_inner_outer_dot
#print axioms tube_angular_patch_range_dot
#print axioms tube_angular_patch_one_dot
#print axioms tube_angular_patch_zero_dot
#print axioms tube_angular_patch_smooth_dot
#print axioms tube_angular_patch_periodic_dot
#print axioms tube_angular_centers_shifted_dot
#print axioms tube_angular_phaseD_half_angle_dot
#print axioms tube_angular_shifted_half_distance_guard_dot
#print axioms tube_angular_partition_sum_dot
#print axioms tube_angular_partition_range_dot
#print axioms tube_angular_partition_smoothAt_dot
#print axioms tube_angular_partition_periodic_dot
#print axioms tube_angular_partition_critical_support_dot
#print axioms tube_angular_partition_rest_deriv_dot
#print axioms tube_angular_phase_exp_periodic_dot
#print axioms tube_angular_partition_integral_shift_dot
#print axioms tube_angular_actual_integrand_periodic_dot
end Wigner.Opposing.Tube
