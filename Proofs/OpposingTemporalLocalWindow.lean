module
public import OpposingTemporalLocalAlgebra

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

def collar (a b r : ℝ) := Ioo (a-r) (b+r)

variable {a b r : ℝ}

theorem collar.inside (hr : 0 < r) : Icc a b ⊆ collar a b r :=
  fun _ hx => ⟨(sub_lt_self _ hr).trans_le hx.1, hx.2.trans_lt (lt_add_of_pos_right _ hr)⟩

structure Window (a b r : ℝ) where
  cut : ℝ → ℝ
  smooth : ContDiff ℝ ∞ cut
  support : tsupport cut ⊆ collar a b r
  value : ∀ x, cut x ∈ Icc (0:ℝ) 1
  full : ∀ x ∈ Icc a b, cut x = 1
  compact : HasCompactSupport cut

def window (hab : a ≤ b) (hr : 0 < r) : Window a b r := by
  let f : ContDiffBump ((a+b)/2) := ⟨(b-a)/2+r/3,(b-a)/2+2*r/3,by linarith,by linarith⟩
  refine ⟨f, f.contDiff, ?_,fun _ => ⟨f.nonneg,f.le_one⟩,?_,f.hasCompactSupport⟩
  · rw [f.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change -((b-a)/2+2*r/3) ≤ x-(a+b)/2 ∧ x-(a+b)/2 ≤ (b-a)/2+2*r/3 at hx
    exact ⟨by linarith,by linarith⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -((b-a)/2+r/3) ≤ x-(a+b)/2 ∧ x-(a+b)/2 ≤ (b-a)/2+r/3
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

structure Retraction (a b r : ℝ) where
  map : ℝ → ℝ
  smooth : ContDiff ℝ ∞ map
  image : ∀ x, map x ∈ collar a b r
  fixed : ∀ x ∈ Icc a b, map x = x
  bound : ℝ
  one : 1 ≤ bound
  slope : ∀ x, |deriv map x| ≤ bound

def retraction (hab : a ≤ b) (hr : 0 < r) : Retraction a b r := by
  let m := (a+b)/2
  let f := window hab hr
  let g := fun x => f.cut x * (x-m)
  have hg : ContDiff ℝ ∞ g := f.smooth.mul (contDiff_id.sub contDiff_const)
  have hk : HasCompactSupport g := f.compact.mul_right (f':=fun x => x-m)
  have hb := hk.deriv.exists_bound_of_continuous (contDiff_infty_iff_deriv.mp hg).2.continuous
  let D := Classical.choose hb
  refine ⟨fun x => m + g x,contDiff_const.add hg,?_,?_,max 1 D,le_max_left _ _,?_⟩
  · intro x
    have hm : m ∈ collar a b r := collar.inside hr ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
    by_cases hx : x ∈ collar a b r
    · exact (convex_Ioo _ _).add_smul_sub_mem hm hx (f.value x)
    · have he := (notMem_tsupport_iff_eventuallyEq.mp (mt (@f.support x) hx)).eq_of_nhds
      change f.cut x = 0 at he
      simpa [g,he] using hm
  · intro x hx
    simp [g,f.full x hx]
  · intro x
    have h := (hg.differentiable (by simp) x).hasDerivAt
    rw [(h.const_add m).deriv,← Real.norm_eq_abs]
    exact (Classical.choose_spec hb x).trans (le_max_right _ _)

end Flandrin.OpposingTemporal.Stationary.Local
