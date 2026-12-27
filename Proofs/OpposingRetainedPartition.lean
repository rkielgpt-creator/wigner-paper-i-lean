module
public import OpposingRetainedShells

@[expose] public section

/-! Choose the small and large windows together, then decrease the low
range. The exterior mask vanishes on the entire near-time set. -/
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low OpposingCutoff.Small

variable {ε δ μ A s T a R M q d u v : ℝ}

structure RetainedWindows (ε δ μ A a R s T d u v : ℝ) : Prop where
  window : LowWindow (paperB ε) δ μ A a R
  small : SupportChoice A R (shellInner ε a) s d
  radius : s ≤ a
  cover : √(3/μ) ≤ T
  large : OutputWindow ε s T δ A d u v

theorem retained_windows (w : LowWindow (paperB ε) δ μ A a R) :
    ∃ s T d u v, RetainedWindows ε δ μ A a R s T d u v := by
  obtain ⟨s,g,hs,_,hc⟩ := select_masks w ε
  have hμ := w.initial.band.lower
  let T := √(3/μ)
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨b,u,v,hb⟩ := output_window w hc.out_pos ht
  let d := min g b
  have hd : 0 < d := lt_min hc.gamma_pos hb.threshold
  have hd' : d ≤ b := min_le_right _ _
  have hsmall : SupportChoice A R (shellInner ε a) s d :=
    ⟨hc.out_pos,hd,lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos two_pos w.outer).le)) hc.margin⟩
  have hlarge : OutputWindow ε s T δ A d u v :=
    ⟨hc.out_pos,ht,hd,hd'.trans hb.within,hb.inner,hb.outer,
      fun q z t hq hq' hz ht hg => hb.separation q z t hq (hq'.trans hd') hz ht (hg.trans hd')⟩
  exact ⟨s,T,d,u,v,w,hsmall,hs,le_rfl,hlarge⟩

def exteriorMask (s a R T : ℝ) (y x : Four) :=
  1 - spatialMasks s a R y x - retainedMasks s T y x

theorem RetainedWindows.near_zero (w : RetainedWindows ε δ μ A a R s T d u v)
    {p : ℝ × ℝ} (hp : p ∈ disk δ) {z : ℝ} (hz : z ∈ times)
    (x y : Four) (hn : nearTime μ (deriv (timeA (paperB ε) p) z)
      (deriv (timeC (paperB ε) p) z) (‖x‖^2) (‖y‖^2)) :
    exteriorMask s a R T y x = 0 := by
  have hh := (w.window.initial.energy hp hz (sq_nonneg _) (sq_nonneg _) hn).2
  have hx : ‖x‖ ≤ T := le_trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖y‖])) w.cover
  have hy : ‖y‖ ≤ T := le_trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])) w.cover
  have he := position_identity w.window w.small w.radius one_pos one_pos hp hz x y hn
  rw [EnergyMask.physical_normalized _ (Real.sqrt_pos.mpr one_pos) x,
    EnergyMask.physical_normalized _ (mul_pos one_pos (Real.sqrt_pos.mpr one_pos)) y] at he
  unfold exteriorMask spatialMasks retainedMasks
  change 1 - _ - (((diskMask T).fn (‖x‖^2) * (1-(diskMask (s/2)).fn (‖x‖^2)):ℝ):ℂ) *
      ((diskMask T).fn (‖y‖^2):ℂ) = 0
  rw [diskMask_one w.large.large (norm_nonneg x) hx,
    diskMask_one w.large.large (norm_nonneg y) hy,← Complex.ofReal_mul,he]
  push_cast
  ring

theorem RetainedWindows.exterior (w : RetainedWindows ε δ μ A a R s T d u v)
    {p : ℝ × ℝ} (hp : p ∈ disk δ) {z : ℝ} (hz : z ∈ times)
    (x y : Four) (hm : exteriorMask s a R T y x ≠ 0) :
    ¬ nearTime μ (deriv (timeA (paperB ε) p) z)
      (deriv (timeC (paperB ε) p) z) (‖x‖^2) (‖y‖^2) :=
  fun hn => hm (w.near_zero hp hz x y hn)

end Flandrin.OpposingShell
