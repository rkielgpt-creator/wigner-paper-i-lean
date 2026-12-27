module
public import WignerSupplementGroupDoubleShiftDot
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! A two-axis factor and its derivative in the base variable.
The integrals give continuous extensions on the axes themselves. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Filter Set Metric
open scoped Topology

abbrev ShiftArgs := ℝ × ℝ × ℝ × ℝ

namespace ShiftArgs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flat (F : ShiftArgs → E) : Prop :=
  (∀ x y h, F (x,y,h,0) = 0) ∧ (∀ x y k, F (x,y,0,k) = 0)

def dx (F : ShiftArgs → E) (p : ShiftArgs) :=
  fderiv ℝ F p (1,0,0,0)

def dh (F : ShiftArgs → E) (p : ShiftArgs) :=
  fderiv ℝ F p (0,0,1,0)

def dk (F : ShiftArgs → E) (p : ShiftArgs) :=
  fderiv ℝ F p (0,0,0,1)

def corner (F : ShiftArgs → E) :=
  deriv (fun k => deriv (fun h => F (0,0,h,k)) 0) 0

theorem smooth_dx {F : ShiftArgs → E} (hf : ContDiff ℝ 3 F) :
    ContDiff ℝ 2 (dx F) :=
  (hf.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiff_const

theorem smooth_dh {F : ShiftArgs → E} (hf : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (dh F) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

theorem continuous_dk {F : ShiftArgs → E} (hf : ContDiff ℝ 1 F) :
    Continuous (dk F) :=
  ((hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
    (contDiff_const (c := ((0,0,0,1) : ShiftArgs)))).continuous

theorem dx_deriv {F : ShiftArgs → E} (hf : ContDiff ℝ 3 F) (x y h k : ℝ) :
    HasDerivAt (fun t => F (t,y,h,k)) (dx F (x,y,h,k)) x := by
  have h₁ : HasDerivAt (fun t => (t,y,h,k)) ((1,0,0,0) : ShiftArgs) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x (y,h,k))
  exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt x h₁

theorem dh_deriv {F : ShiftArgs → E} (hf : ContDiff ℝ 2 F) (x y h k : ℝ) :
    HasDerivAt (fun t => F (x,y,t,k)) (dh F (x,y,h,k)) h := by
  have h₁ : HasDerivAt (fun t => (x,y,t,k)) ((0,0,1,0) : ShiftArgs) h :=
    (hasDerivAt_const h x).prodMk ((hasDerivAt_const h y).prodMk
      ((hasDerivAt_id' h).prodMk (hasDerivAt_const h k)))
  exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt h h₁

theorem dk_deriv {F : ShiftArgs → E} (hf : ContDiff ℝ 1 F) (x y h k : ℝ) :
    HasDerivAt (fun t => F (x,y,h,t)) (dk F (x,y,h,k)) k := by
  have h₁ : HasDerivAt (fun t => (x,y,h,t)) ((0,0,0,1) : ShiftArgs) k :=
    (hasDerivAt_const k x).prodMk ((hasDerivAt_const k y).prodMk
      ((hasDerivAt_const k h).prodMk (hasDerivAt_id' k)))
  exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt k h₁

theorem dx_flat {F : ShiftArgs → E} (hf : ContDiff ℝ 3 F) (ha : flat F) :
    flat (dx F) := by
  constructor
  · intro x y h
    rw [← (dx_deriv hf x y h 0).deriv]
    simp [ha.1]
  · intro x y k
    rw [← (dx_deriv hf x y 0 k).deriv]
    simp [ha.2]

def average (F : ShiftArgs → E) (p : ShiftArgs) :=
  ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
    dk (dh F) (p.1,p.2.1,p.2.2.1*s,p.2.2.2*t)

theorem continuous_average {F : ShiftArgs → E} (hf : ContDiff ℝ 2 F) :
    Continuous (average F) := by
  unfold average
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ShiftArgs × ℝ => ∫ t in (0:ℝ)..1,
    dk (dh F) (p.1.1,p.1.2.1,p.1.2.2.1*p.2,p.1.2.2.2*t))
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_dk (smooth_dh hf)).comp
    (f := fun p : (ShiftArgs × ℝ) × ℝ =>
      (p.1.1.1,p.1.1.2.1,p.1.1.2.2.1*p.1.2,p.1.1.2.2.2*p.2)) (by fun_prop)

variable [CompleteSpace E]

theorem average_factor {F : ShiftArgs → E} (hf : ContDiff ℝ 2 F) (ha : flat F)
    (x y h k : ℝ) : F (x,y,h,k) = (h*k) • average F (x,y,h,k) :=
  two_axis_factor_exact_dot (fun a b => F (x,y,a,b)) (fun a b => dh F (x,y,a,b))
    (fun a b => dk (dh F) (x,y,a,b)) (ha.1 x y) (ha.2 x y)
    (dh_deriv hf x y) (dk_deriv (smooth_dh hf) x y)
    (fun b => (smooth_dh hf).continuous.comp (f := fun t => (x,y,t,b)) (by fun_prop))
    (fun a => (continuous_dk (smooth_dh hf)).comp (f := fun t => (x,y,a,t)) (by fun_prop))
    h k

theorem average_zero {F : ShiftArgs → E} (hf : ContDiff ℝ 2 F) :
    average F 0 = corner F := by
  have he : (fun k => deriv (fun h => F (0,0,h,k)) 0) =
      fun k => dh F (0,0,0,k) := funext fun k => (dh_deriv hf 0 0 0 k).deriv
  rw [corner,he,(dk_deriv (smooth_dh hf) 0 0 0 0).deriv]
  change average F (0,0,0,0) = _
  simp [average]
#print axioms average_factor
#print axioms average_zero
end ShiftArgs
end Flandrin.Graph
