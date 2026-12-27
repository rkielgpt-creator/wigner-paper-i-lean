module
public import LocalBandComparison
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-! The local third derivative criterion for the mixed logarithm. -/
noncomputable section
namespace Flandrin.Graph
open Filter Set Metric
open scoped Topology
namespace MixedLog
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : ℝ → ℝ → E} {x y : ℝ}

def partialX (F : ℝ → ℝ → E) (x y : ℝ) := fderiv ℝ (Function.uncurry F) (x,y) (1,0)
def partialY (F : ℝ → ℝ → E) (x y : ℝ) := fderiv ℝ (Function.uncurry F) (x,y) (0,1)

theorem partialX_at (h : DifferentiableAt ℝ (Function.uncurry F) (x,y)) :
    HasDerivAt (fun t => F t y) (partialX F x y) x := by
  have ht : HasDerivAt (fun t => (t,y)) ((1,0):ℝ × ℝ) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact h.hasFDerivAt.comp_hasDerivAt x ht

theorem partialY_at (h : DifferentiableAt ℝ (Function.uncurry F) (x,y)) :
    HasDerivAt (fun t => F x t) (partialY F x y) y := by
  have ht : HasDerivAt (fun t => (x,t)) ((0,1):ℝ × ℝ) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact h.hasFDerivAt.comp_hasDerivAt y ht

theorem partialX_diff {m n : WithTop ℕ∞} {p : ℝ × ℝ}
    (h : ContDiffAt ℝ n (Function.uncurry F) p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry (partialX F)) p :=
  (h.fderiv_right hm).clm_apply (contDiffAt_const (c := ((1,0):ℝ × ℝ)))

theorem partialY_diff {m n : WithTop ℕ∞} {p : ℝ × ℝ}
    (h : ContDiffAt ℝ n (Function.uncurry F) p) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (Function.uncurry (partialY F)) p :=
  (h.fderiv_right hm).clm_apply (contDiffAt_const (c := ((0,1):ℝ × ℝ)))

theorem corner_zero (h : ContDiffAt ℝ 3 (Function.uncurry F) 0)
    (hz : deriv (fun y => deriv (fun x => F x y) 0) 0 = 0) :
    partialY (partialX F) 0 0 = 0 := by
  have hm := partialX_diff h (show (2:WithTop ℕ∞)+1 ≤ 3 by norm_num)
  have h' : HasDerivAt (fun y => partialX F 0 y) (partialY (partialX F) 0 0) 0 :=
    partialY_at (hm.differentiableAt (by norm_num))
  have ht : Tendsto (fun y : ℝ => ((0:ℝ),y)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  rw [← h'.deriv,←hz]
  apply EventuallyEq.deriv_eq
  filter_upwards [ht.eventually (h.eventually (by simp))] with t hh
  exact (partialX_at (x := 0) (y := t) (hh.differentiableAt (by norm_num))).deriv.symm


theorem of_smooth (h : ContDiffAt ℝ 3 (Function.uncurry F) 0)
    (hx : ∀ x, F x 0 = 0) (hy : ∀ y, F 0 y = 0)
    (hz : deriv (fun y => deriv (fun x => F x y) 0) 0 = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ s : ℝ, s ≤ r → Nonempty (MixedLog F s C) := by
  let D := partialX F
  let M := partialY D
  let X := partialX M
  let Y := partialY M
  let C := max ‖X 0 0‖ ‖Y 0 0‖ + 1
  have hD := partialX_diff h (show (2:WithTop ℕ∞)+1 ≤ 3 by norm_num)
  have hM := partialY_diff hD (show (1:WithTop ℕ∞)+1 ≤ 2 by norm_num)
  have hX := (partialX_diff hM (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num)).continuousAt
  have hY := (partialY_diff hM (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num)).continuousAt
  have hx' : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ‖X p.1 p.2‖ < C :=
    hX.norm.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt (lt_add_one _)))
  have hy' : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ‖Y p.1 p.2‖ < C :=
    hY.norm.eventually (gt_mem_nhds ((le_max_right _ _).trans_lt (lt_add_one _)))
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((h.eventually (by simp)).and (hx'.and hy'))
  refine ⟨r,C,hr,by unfold C;positivity,?_⟩
  intro s hs
  have hm {x y : ℝ} (a : |x| ≤ s) (b : |y| ≤ s) : (x,y) ∈ closedBall (0 : ℝ × ℝ) r := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_le a b).trans hs
  have hd {x y : ℝ} (a : |x| ≤ s) (b : |y| ≤ s) :
      ContDiffAt ℝ 2 (Function.uncurry D) (x,y) :=
    partialX_diff (he (hm a b)).1 (by norm_num)
  have hq {x y : ℝ} (a : |x| ≤ s) (b : |y| ≤ s) :
      ContDiffAt ℝ 1 (Function.uncurry M) (x,y) :=
    partialY_diff (hd a b) (by norm_num)
  refine ⟨⟨D,M,X,Y,by unfold C;positivity,hx,hy,corner_zero h hz,?_,?_,?_,?_,?_,?_,?_,?_,
    fun _ _ a b => (he (hm a b)).2.1.le,fun _ _ a b => (he (hm a b)).2.2.le⟩⟩
  · exact fun _ _ a b => partialX_at ((he (hm a b)).1.differentiableAt (by norm_num))
  · exact fun _ _ a b => partialY_at ((hd a b).differentiableAt (by norm_num))
  · exact fun _ _ a b => partialX_at ((hq a b).differentiableAt (by norm_num))
  · exact fun _ _ a b => partialY_at ((hq a b).differentiableAt (by norm_num))
  · intro y b x a
    exact ((hd (abs_le.mpr a) b).continuousAt.comp (f := fun t => (t,y))
      (by fun_prop)).continuousWithinAt
  · intro x a y b
    exact ((hq a (abs_le.mpr b)).continuousAt.comp (f := fun t => (x,t))
      (by fun_prop)).continuousWithinAt
  · intro y b x a
    have hc := (partialX_diff (hq (abs_le.mpr a) b)
      (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num)).continuousAt
    exact (hc.comp (f := fun t => (t,y)) (by fun_prop)).continuousWithinAt
  · intro x a y b
    have hc := (partialY_diff (hq a (abs_le.mpr b))
      (show (0:WithTop ℕ∞)+1 ≤ 1 by norm_num)).continuousAt
    exact (hc.comp (f := fun t => (x,t)) (by fun_prop)).continuousWithinAt

#print axioms of_smooth
end MixedLog
end Flandrin.Graph
