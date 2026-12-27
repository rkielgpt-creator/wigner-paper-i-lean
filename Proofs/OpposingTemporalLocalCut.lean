module
public import OpposingTemporalLocalWindow

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

def fieldBox (a b c d r : ℝ) := collar c d r ×ˢ collar a b r

structure Mask (a b c d r : ℝ) where
  cut : Plane → ℝ
  smooth : ContDiff ℝ ∞ cut
  support : tsupport cut ⊆ fieldBox a b c d r
  full : ∀ t ∈ Icc c d, ∀ w ∈ Icc a b, cut (t,w) = 1
  cost : ℝ
  one : 1 ≤ cost
  jets : ∀ n ≤ (2:ℕ), ∀ x ∈ fieldBox a b c d r, 4*‖iteratedFDeriv ℝ n cut x‖ ≤ cost

variable {ι : Type} {a b c d r : ℝ}

theorem fieldBox.closed : fieldBox a b c d r ⊆ Icc (c-r) (d+r) ×ˢ Icc (a-r) (b+r) :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem fieldBox.compact (ι : Type) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    Control (fieldBox a b c d r) (fun _ : ι => f) :=
  (Control.fixed ι (isCompact_Icc.prod isCompact_Icc) hf).mono fieldBox.closed

theorem lift_support {E : Type} [TopologicalSpace E] {f : ℝ → ℝ} {g : E → ℝ}
    (hg : Continuous g) {x : E} (hx : x ∈ tsupport (fun p => f (g p))) :
    g x ∈ tsupport f := by
  by_contra h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  exact (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto hg.continuousAt

def mask (hab : a ≤ b) (hcd : c ≤ d) (hr : 0 < r) : Mask a b c d r := by
  let t := window hcd hr
  let w := window hab hr
  let m := fun x : Plane => t.cut x.1 * w.cut x.2
  have hs : ContDiff ℝ ∞ m := (t.smooth.comp contDiff_fst).mul (w.smooth.comp contDiff_snd)
  have hb := (fieldBox.compact (a:=a) (b:=b) (c:=c) (d:=d) (r:=r) Unit hs).up 2
  let K := Classical.choose hb
  have hK : 1 ≤ K := (Classical.choose_spec hb).1
  refine ⟨m,hs,?_,?_,4*K,by linarith,?_⟩
  · intro x hx
    exact ⟨t.support (lift_support continuous_fst (tsupport_mul_subset_left hx)),
      w.support (lift_support continuous_snd (tsupport_mul_subset_right hx))⟩
  · intro u hu v hv
    simp [m,t.full _ hu,w.full _ hv]
  · intro n hn x hx
    exact mul_le_mul_of_nonneg_left ((Classical.choose_spec hb).2 n hn () x hx) (by norm_num)

def truncate (m : Mask a b c d r) (f : Plane → ℝ) (x : Plane) := m.cut x * f x

variable (m : Mask a b c d r) {f : ι → Plane → ℝ}

theorem Mask.vanish (f : Plane → ℝ) {x : Plane} (hx : x ∉ fieldBox a b c d r) :
    x ∉ tsupport (truncate m f) :=
  mt (fun h => m.support (tsupport_mul_subset_left h)) hx

theorem Mask.jet_zero (f : Plane → ℝ) {x : Plane} (hx : x ∉ fieldBox a b c d r) (n : ℕ) :
    iteratedFDeriv ℝ n (truncate m f) x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp
    (mt (fun h => tsupport_iteratedFDeriv_subset n h) (m.vanish f hx))).eq_of_nhds

theorem Control.trunc_smooth (h : Control (fieldBox a b c d r) f) (i : ι) :
    ContDiff ℝ ∞ (truncate m (f i)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ fieldBox a b c d r
  · exact m.smooth.contDiffAt.mul (h.smooth i x hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (m.vanish (f i) hx))

theorem Control.trunc (h : Control (fieldBox a b c d r) f) :
    Control univ (fun i => truncate m (f i)) := by
  refine ⟨fun i x _ => (h.trunc_smooth m i).contDiffAt,fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := ((fieldBox.compact ι m.smooth).mul h).bounds n
  refine ⟨A,hA,fun i x _ => ?_⟩
  by_cases hx : x ∈ fieldBox a b c d r
  · exact ha i x hx
  · rw [m.jet_zero _ hx,norm_zero]
    exact hA

def JetTwo (S : Set Plane) (f : Plane → ℝ) (ε : ℝ) :=
  ∀ n ≤ (2:ℕ), ∀ x ∈ S, ‖iteratedFDeriv ℝ n f x‖ ≤ ε

theorem Control.trunc_two (h : Control (fieldBox a b c d r) f)
    {i : ι} {ε : ℝ} (he : 0 ≤ ε) (hj : JetTwo (fieldBox a b c d r) (f i) ε) :
    JetTwo univ (truncate m (f i)) (m.cost*ε) := by
  have h₀ := m.one
  intro n hn x _
  by_cases hx : x ∈ fieldBox a b c d r
  · have h1 : ∀ j ≤ n, ‖iteratedFDeriv ℝ j m.cut x‖ ≤ m.cost/4 := by
      intro j h
      linarith [m.jets j (h.trans hn) x hx]
    refine (jet_mul m.smooth.contDiffAt (h.smooth i x hx) (by positivity) h1
      (fun j h => hj j (h.trans hn) x hx)).trans ?_
    apply mul_le_mul_of_nonneg_right _ he
    have hl : (2:ℝ)^n ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hn
    nlinarith
  · rw [m.jet_zero _ hx,norm_zero]
    positivity

end Flandrin.OpposingTemporal.Stationary.Local
