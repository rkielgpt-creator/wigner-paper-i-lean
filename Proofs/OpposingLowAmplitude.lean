module
public import OpposingLowGaussian
public import OpposingLowProduct

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

abbrev Amp := ℝ → ℝ → ℝ → ℂ
def Params.attach (s : Params) (β : ℝ) (H : Amp) : Amp :=
  fun z W U => H z W U * s.gaussian β z W U

structure Cutoffs (a b c d : ℝ) (H : ι → Amp) : Prop where
  control : Control (basicBox a b c d) (fun i => Function.uncurry (entry (H i)))
  support : ∀ i, Stationary.interior a b c d (1/2) 2 (entry (H i))

variable {f : ι → Params} {H : ι → Amp}

theorem Cutoffs.times (h : Cutoffs a b c d H) {F : ι → Amp}
    (hs : Control (basicBox a b c d) (fun i => Function.uncurry (entry (F i)))) :
    Cutoffs a b c d (fun i z W U => H i z W U * F i z W U) :=
  ⟨product h.control hs,fun i =>
    (tsupport_mul_subset_left (f:=Function.uncurry (entry (H i)))
      (g:=Function.uncurry (entry (F i)))).trans (h.support i)⟩

theorem Cutoffs.fixed (ι : Type) {H : Amp} (hs : SmoothFamily (entry H))
    (hi : Stationary.interior a b c d (1/2) 2 (entry H)) :
    Cutoffs a b c d (fun _ : ι => H) :=
  ⟨Control.fixed ι (isCompact_Icc.prod (box.compact _ _ _ _)) hs,fun _ => hi⟩

theorem Cutoffs.amplitude (h : Cutoffs a b c d H) :
    ∃ C, ∀ i, Amplitude a b c d (1/2) 2 C 1 (H i) := by
  obtain ⟨C,hC,hb⟩ := h.control.up 10
  refine ⟨C,fun i => ⟨zero_le_one.trans hC,h.support i,?_,?_⟩⟩
  · intro x hx
    have hi := (h.support i).subset hx
    exact h.control.smooth i _ ⟨Ioo_subset_Icc_self hi.1,hi.2⟩
  · intro k hk x hx
    rw [one_pow,mul_one]
    exact hb k hk i x hx

theorem Chart.packet (h : Chart β a b c d r δ μ A)
    (hv : ∀ i, Valid δ (f i)) (hc : Cutoffs a b c d H) :
    ∃ C, ∀ i, Packet a b c d (1/2) 2 C (f i).lambda 1 (f i).rho
      ((f i).attach β (H i)) := by
  have ha : Cutoffs a b c d (fun i => (f i).attach β (H i)) :=
    hc.times (F:=fun i => (f i).gaussian β) (h.gaussian hv)
  obtain ⟨C,hC⟩ := ha.amplitude
  exact ⟨C,fun i => (hC i).packet h.panel.input h.panel.output (by norm_num) le_rfl
    (by rw [one_pow]; exact (hv i).lambda) (hv i).radial (hv i).small⟩

/-- At every order the original fixed-Cartesian parameter jets obey
Dot's physical damping bound on this very same chart. -/
theorem Chart.cartesian (h : Chart β a b c d r δ μ A) (n : ℕ) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
      ∀ s : Params, Valid δ s → ∀ z ∈ Icc (1/2:ℝ) 2, ∀ U ∈ Icc c d, ∀ W ∈ Icc a b,
      ‖iteratedFDeriv ℝ n (fun p => Complex.exp
        (lowResidualExponent β (vecX U) (s.direction W) p)) (s.point z)‖ ≤
          C * Real.exp (-c₀*(U+s.rho^2*W)) := by
  obtain ⟨C,c₀,hC,hc₀,hj⟩ := low_actual_gaussian_all_jets h.band.base
    ((disk_compact δ).prod isCompact_Icc) h.band.domain n
  refine ⟨C,c₀,hC,hc₀,fun s hv z hz U hu W hw => ?_⟩
  have ht := h.panel.inside (collar.inside h.panel.margin hz)
  have h₁ := hv.detuning h.band ht
  have h₂ : |gamma β (s.q*z) (s.time β z)| ≤ 1 :=
    by rw [h₁]; exact hv.size.trans h.band.small
  have h₃ : ((s.q,gamma β (s.q*z) (s.time β z)),z) ∈ disk δ ×ˢ times :=
    by rw [h₁]; exact ⟨hv.member,ht⟩
  have hm := hj (vecX U) (s.direction W) (zero_lt_one.trans_le hv.radius) hv.lower
    hv.qpos (hv.upper.trans h.band.small) (times_pos ht) hz.2 (hv.time_pos h.band ht) h₂ h₃
  rw [h₁,squareX ((h.panel.margin.trans h.panel.right).le.trans hu.1),
    Params.direction,squareY ((h.panel.margin.trans h.panel.left).le.trans hw.1)] at hm
  exact hm

end Flandrin.OpposingTemporal.Stationary.Low
