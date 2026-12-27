module
public import OpposingSmallActual
public import OpposingSmallCompact
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! Smooth dependence of the Cartesian amplitudes on the six
residual coefficients and the normalized input position. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Metric Wigner.Opposing.Tube
open scoped ContDiff SchwartzMap

abbrev GaussianArgs := (Fin 6 → ℝ) × Four

def masked (s a R : ℝ) (p : GaussianArgs × Four) : ℂ :=
  Complex.exp (∑ i, p.1.1 i • lowWeights (coord p.2) (coord p.1.2) i) *
    spatialMasks s a R p.1.2 p.2

theorem weight_smooth (i : Fin 6) :
    ContDiff ℝ ∞ (fun p : GaussianArgs × Four =>
      lowWeights (coord p.2) (coord p.1.2) i) := by
  have hx : ContDiff ℝ ∞ (fun p : GaussianArgs × Four => p.2) := contDiff_snd
  have hy : ContDiff ℝ ∞ (fun p : GaussianArgs × Four => p.1.2) := contDiff_snd.comp contDiff_fst
  have hX := Complex.ofRealCLM.contDiff.comp (hx.norm_sq (𝕜 := ℝ))
  have hY := Complex.ofRealCLM.contDiff.comp (hy.norm_sq (𝕜 := ℝ))
  have hXY := Complex.ofRealCLM.contDiff.comp (hx.inner ℝ hy)
  fin_cases i <;> simp [lowWeights,coord_square,coord_scalar,-Complex.ofReal_pow]
  · exact hX.neg
  · exact hY.neg
  · exact hXY
  · exact (hX.mul contDiff_const).neg
  · exact (hY.mul contDiff_const).neg
  · exact hXY.mul contDiff_const

theorem masked_smooth (s a R : ℝ) : ContDiff ℝ ∞ (masked s a R) := by
  have h : ContDiff ℝ ∞ (fun p : GaussianArgs × Four =>
      ∑ i, p.1.1 i • lowWeights (coord p.2) (coord p.1.2) i) := by
    refine ContDiff.sum (fun i _ => ?_)
    exact (show ContDiff ℝ ∞ (fun p : GaussianArgs × Four => p.1.1 i)
      by fun_prop).smul (weight_smooth i)
  have hx := (diskMask (s/2)).smooth.comp
    (show ContDiff ℝ ∞ (fun p : GaussianArgs × Four => ‖p.2‖^2) from contDiff_snd.norm_sq (𝕜 := ℝ))
  have hy := (annularMask a R).smooth.comp
    (show ContDiff ℝ ∞ (fun p : GaussianArgs × Four => ‖p.1.2‖^2) from (contDiff_snd.comp contDiff_fst).norm_sq (𝕜 := ℝ))
  exact h.cexp.mul ((Complex.ofRealCLM.contDiff.comp hx).mul
    (Complex.ofRealCLM.contDiff.comp hy))

variable {s : ℝ}

theorem masked_support (hs : 0 < s) (a R : ℝ) (p : GaussianArgs) :
    tsupport (fun x : Four => masked s a R (p,x)) ⊆ closedBall 0 s := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  apply hx
  simp [masked,spatialMasks,diskMask_zero (half_pos hs) (by linarith : 2*(s/2) ≤ ‖x‖)]

def maskedFamily (hs : 0 < s) (a R : ℝ) (p : GaussianArgs) : 𝓢(Four,ℂ) :=
  let hc : HasCompactSupport (fun x : Four => masked s a R (p,x)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (masked_support hs a R p)
  hc.toSchwartzMap ((masked_smooth s a R).comp (contDiff_const.prodMk contDiff_id))

open OpposingTemporal.Stationary.Low

def keys (β : ℝ) (p : LowResidualPoint) (i : Fin 6) :=
  lowResidualCoeff β (residualIndex i) p

def keyRange (β δ : ℝ) :=
  (keys β) '' (Icc (0:ℝ) 1 ×ˢ (disk δ ×ˢ times))

variable {β M q z t δ μ A a R γ₀ : ℝ}

theorem compact_keys (w : LowWindow β δ μ A a R) : IsCompact (keyRange β δ) := by
  unfold keyRange
  apply ((show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc).prod ((disk_compact δ).prod
    (show IsCompact times from isCompact_Icc))).image_of_continuousOn
  apply continuousOn_pi.mpr
  intro i
  exact (lowResidualCoeff_smooth (zero_lt_one.trans_le w.initial.band.base)
    (residualIndex i)).continuousOn.mono (fun _ h => w.initial.band.domain h.2)

def cartKeys (β M q z t : ℝ) :=
  keys β ((1/M)/q,((q,gamma β (q*z) t),z))

theorem cartKeys_mem (hM : 0 < M) (hq : 0 < q) (hL : 1 ≤ M*q)
    (hq' : q ≤ δ) (hz : z ∈ times) (hg : |gamma β (q*z) t| ≤ δ) :
    cartKeys β M q z t ∈ keyRange β δ := by
  refine ⟨((1/M)/q,((q,gamma β (q*z) t),z)),⟨⟨by positivity,?_⟩,disk_mem hq.le hq' hg,hz⟩,rfl⟩
  rw [div_le_iff₀ hq,one_mul,div_le_iff₀ hM,mul_comm q]
  exact hL

def cartFamily (hs : 0 < s) (a R β M q z t : ℝ) (y : Four) : 𝓢(Four,ℂ) :=
  maskedFamily hs a R (cartKeys β M q z t,y)

theorem family_value (hs : 0 < s) (a R β M q z t : ℝ) (y x : Four) :
    cartFamily hs a R β M q z t y x =
      Complex.exp (residual β M q z t y x) * spatialMasks s a R y x := rfl

variable {ι : Type*} [Fintype ι]

/-- A single constant for all normalized shell scales and temporal
parameters. In particular the bound is independent of detuning. -/
theorem family_jet (w : LowWindow β δ μ A a R) (hs : 0 < s)
    (b : OrthonormalBasis ι ℝ Four) (n : ℕ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ M q z t : ℝ, 0 < M → 0 < q → 1 ≤ M*q →
      q ≤ δ → z ∈ times → |gamma β (q*z) t| ≤ δ →
      ∀ y : Four, ‖y‖ ≤ 2*R → jet b n (cartFamily hs a R β M q z t y) ≤ J := by
  have hc := (compact_keys w).prod (isCompact_closedBall (0:Four) (2*R))
  obtain ⟨J,hJ,h⟩ := compact_jet (H := maskedFamily hs a R) hc (masked_smooth s a R)
    (fun _ _ => rfl) (masked_support hs a R) b n
  refine ⟨J,hJ,fun M q z t hM hq hL hq' hz hg y hy => ?_⟩
  exact h (cartKeys β M q z t,y)
    ⟨cartKeys_mem hM hq hL hq' hz hg,by simpa only [mem_closedBall,dist_zero_right] using hy⟩

#print axioms masked_smooth
#print axioms family_value
#print axioms family_jet
end Flandrin.OpposingCutoff.Small
