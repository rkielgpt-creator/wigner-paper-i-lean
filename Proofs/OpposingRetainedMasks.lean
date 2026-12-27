module
public import OpposingRetainedColumn

@[expose] public section

/-! Rectangular compact truncation of G. The input disk includes the
origin. The output annulus includes the full complement of the small
output cutoff inside the retained energy range. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Metric InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ContDiff SchwartzMap

def retainedMasks (s T : ℝ) (y x : Four) : ℂ :=
  ((annularMask s T).fn (‖x‖^2) : ℂ) * ((diskMask T).fn (‖y‖^2) : ℂ)

def retainedBlock (s T M q : ℝ) (H : PhysOp 4) : PhysOp 4 :=
  ((((annularMask s T).physical 4 (√M)).position).comp H).comp
    ((diskMask T).physical 4 (q*√M)).position

def retainedAmplitude (s T : ℝ) (p : GaussianArgs × Four) : ℂ :=
  Complex.exp (∑ i, p.1.1 i • lowWeights (coord p.2) (coord p.1.2) i) *
    retainedMasks s T p.1.2 p.2

theorem retained_smooth (s T : ℝ) : ContDiff ℝ ∞ (retainedAmplitude s T) := by
  have h : ContDiff ℝ ∞ (fun p : GaussianArgs × Four =>
      ∑ i, p.1.1 i • lowWeights (coord p.2) (coord p.1.2) i) := by
    refine ContDiff.sum (fun i _ => ?_)
    exact (show ContDiff ℝ ∞ (fun p : GaussianArgs × Four => p.1.1 i)
      by fun_prop).smul (weight_smooth i)
  have hx := (annularMask s T).smooth.comp
    (show ContDiff ℝ ∞ (fun p : GaussianArgs × Four => ‖p.2‖^2) from contDiff_snd.norm_sq (𝕜:=ℝ))
  have hy := (diskMask T).smooth.comp
    (show ContDiff ℝ ∞ (fun p : GaussianArgs × Four => ‖p.1.2‖^2)
      from (contDiff_snd.comp contDiff_fst).norm_sq (𝕜:=ℝ))
  exact h.cexp.mul ((Complex.ofRealCLM.contDiff.comp hx).mul
    (Complex.ofRealCLM.contDiff.comp hy))

variable {s T ε δ μ A a R M q z t : ℝ}

theorem retained_outer (s : ℝ) (hT : 0 < T) (p : GaussianArgs) :
    tsupport (fun x : Four => retainedAmplitude s T (p,x)) ⊆ closedBall 0 (2*T) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  apply hx
  simp [retainedAmplitude,retainedMasks,annularMask_outer s hT h.le]

def retainedFamily (s : ℝ) (hT : 0 < T) (p : GaussianArgs) : 𝓢(Four,ℂ) :=
  let hc : HasCompactSupport (fun x : Four => retainedAmplitude s T (p,x)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (retained_outer s hT p)
  hc.toSchwartzMap ((retained_smooth s T).comp (contDiff_const.prodMk contDiff_id))

theorem retained_support (hs : 0 < s) (hT : 0 < T) (p : GaussianArgs) :
    ∀ x ∈ tsupport (retainedFamily s hT p : Four → ℂ), s/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T := by
  have hi : tsupport (fun x : Four => retainedAmplitude s T (p,x)) ⊆
      {x : Four | s/2 ≤ ‖x‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro x hx
    change s/2 ≤ ‖x‖
    by_contra! h
    apply hx
    simp [retainedAmplitude,retainedMasks,annularMask_inner T hs (norm_nonneg x) h.le]
  intro x hx
  exact ⟨hi hx,by simpa only [mem_closedBall,dist_zero_right] using retained_outer s hT p hx⟩

theorem retained_jet {ι : Type*} [Fintype ι] (w : LowWindow (paperB ε) δ μ A a R)
    (s : ℝ) (hT : 0 < T) (b : OrthonormalBasis ι ℝ Four) (n : ℕ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ M q z t : ℝ, 0 < M → 0 < q → 1 ≤ M*q →
      q ≤ δ → z ∈ times → |gamma (paperB ε) (q*z) t| ≤ δ →
      ∀ y : Four, ‖y‖ ≤ 2*T →
        jet b n (retainedFamily s hT (cartKeys (paperB ε) M q z t,y)) ≤ J := by
  have hc := (compact_keys w).prod (isCompact_closedBall (0:Four) (2*T))
  obtain ⟨J,hJ,h⟩ := compact_jet (H:=retainedFamily s hT) hc (retained_smooth s T)
    (fun _ _ => rfl) (retained_outer s hT) b n
  refine ⟨J,hJ,fun M q z t hM hq hL hq' hz hg y hy => ?_⟩
  exact h (cartKeys (paperB ε) M q z t,y)
    ⟨cartKeys_mem hM hq hL hq' hz hg,by simpa only [mem_closedBall,dist_zero_right] using hy⟩

end Flandrin.OpposingCutoff.Small
