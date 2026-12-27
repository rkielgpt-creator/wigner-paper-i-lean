module
public import OpposingLowPanel
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {e β σ τ t q z γ v a g : ℝ}

theorem shear_pos (e : ℝ) : 1 ≤ shearB e := by unfold shearB; nlinarith [sq_nonneg e]

theorem principal {e σ τ γ t : ℝ} (hs : 0 ≤ σ)
    (ht : t^2/4 = 1+shearB e*τ^2+2*shearB e*τ*γ)
    (hγ : 0 < 1+2*shearB e*τ*γ) :
    0 < (delta (shearB e) (frequency σ τ) t).re ∧
    0 < (Wigner.Opposing.Tube.denominator e (frequency σ τ) t).re := by
  have hβ := shear_pos e
  have hb := zero_lt_one.trans_le hβ
  rw [delta_re,denominator_re]
  constructor
  · nlinarith only [ht,hγ,mul_nonneg hb.le (sq_nonneg σ),mul_nonneg (by positivity : 0 ≤ 1+shearB e) hs]
  · unfold shearB at ht hγ
    nlinarith only [ht,hγ,sq_nonneg τ,mul_nonneg (sq_nonneg e) (sq_nonneg σ)]

theorem detune_small (hb : 1 ≤ β) (hq : 0 ≤ q) (hsmall : q ≤ 1/(8*β))
    (hz : z ∈ Icc (1/2:ℝ) 2) (hg : |γ| ≤ 1) :
    0 < 1+2*β*(q*z)*γ := by
  have h₁ : 0 ≤ 2*β*(q*z) := by
    have : 0 < z := by linarith [hz.1]
    positivity
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 h₁
  have h₃ := mul_le_mul_of_nonneg_left hz.2
    (show 0 ≤ β*q by positivity)
  have h₄ := (le_div_iff₀ (show 0 < 8*β by positivity)).mp hsmall
  linarith

def mix (a v z g : ℝ) : ℂ :=
  (a:ℂ)*(v:ℂ) + 2*Complex.I*(v:ℂ)*(z:ℂ) + 2*(z:ℂ)*(g:ℂ)

theorem mix_ne (ha : a ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) (1/8))
    (hz : z ∈ Icc (1/2:ℝ) 2) (hg : 1/2 ≤ |g|) : mix a v z g ≠ 0 := by
  have he : (mix a v z g).re = a*v + 2*z*g := by simp [mix]
  intro h
  rw [h,Complex.zero_re] at he
  have hl := abs_of_nonneg (mul_nonneg ha.1 hv.1)
  have hu := mul_le_mul ha.2 hv.2 hv.1 zero_le_one
  have hd : |2*z*g| = |a*v| := by rw [show 2*z*g = -(a*v) by linarith,abs_neg]
  rw [abs_mul,abs_of_pos (show 0 < 2*z by linarith [hz.1]),hl] at hd
  nlinarith [mul_le_mul (show 1 ≤ 2*z by linarith [hz.1]) hg (by norm_num) (by linarith [hz.1])]

theorem frequency_ne (hz : 0 < z) (a : ℝ) : frequency a z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [frequency] at hi
  exact hz.ne' hi

theorem positive_ne {x : ℂ} (h : 0 < x.re) : x ≠ 0 :=
  fun he => by rw [he,Complex.zero_re] at h; exact lt_irrefl _ h

theorem power_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hx : 0 < (f x).re) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun y => f y ^ ((j:ℂ)/2)) x := by
  have hl : ContDiffAt ℝ ∞ Complex.log (f x) := (Complex.contDiffAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl hx))).restrict_scalars ℝ
  apply (((hl.comp x hf).mul (contDiffAt_const (c:=((j:ℂ)/2)))).cexp).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne (positive_ne hx)] with y hy
  exact Complex.cpow_def_of_ne_zero hy _

end Flandrin.OpposingTemporal.Stationary.Low
