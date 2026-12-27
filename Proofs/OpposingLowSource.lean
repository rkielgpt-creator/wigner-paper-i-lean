module
public import OpposingLowDomain

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

/-- A fixed smooth cutoff in both energies and both dyadic variables,
allowing either sign of the normalized detuning. -/
structure ChartMask (a b c d : ℝ) (H : VAmplitude) : Prop where
  smooth : ContDiff ℝ ∞ H
  space : ∃ S : Set Physical, IsClosed S ∧ S ⊆ interiorBox a b c d ∧
    ∀ p ∉ S, ∀ g, H (p,g) = 0
  band : ∀ p g, g ∉ gBand → H (p,g) = 0

theorem interior_subset : interiorBox a b c d ⊆ basicBox a b c d :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2.1,Ioo_subset_Icc_self h.2.2⟩

theorem ChartMask.outside (hh : ChartMask a b c d H) (hp : p ∉ basicBox a b c d) (g : ℝ) :
    H (p,g) = 0 := by
  obtain ⟨_,_,hi,hz⟩ := hh.space
  exact hz p (mt (fun hx => interior_subset (hi hx)) hp) g

def tubeAt (e : ℝ) (χ : ℝ → ℂ) (x : Coordinates) :=
  χ (weightTime (shearB e) (weightArg x) -
    Wigner.Opposing.Tube.center (shearB e) (x.1.1.1.1*x.2.1.2.1))

def source (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (x : Coordinates) :=
  H x.2 * tubeAt e χ x * weight e j (weightArg x) * polarGaussian (shearB e) (polarArg x)

theorem gBand_closed : IsClosed gBand :=
  isClosed_Icc.preimage (continuous_abs (G:=ℝ))

theorem source_zero {x : Coordinates} (hz : H x.2 = 0) (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) :
    source e j χ H x = 0 := by simp only [source,hz,zero_mul]

theorem Domain.source_smooth (h : Domain e a b c d r δ μ δ₀ K V) (j : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H) {x : Coordinates} (hu : x.1 ∈ arena δ₀ K) :
    ContDiffAt ℝ ∞ (source e j χ H) x := by
  have hc : IsClosed (basicBox a b c d) :=
    isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  by_cases hx : x.2 ∈ basicBox a b c d ×ˢ gBand
  · obtain ⟨hp,hg⟩ := hx
    obtain ⟨hw,hr⟩ := h.args hu hp hg
    have hb := h.band.base
    have ht : ContDiffAt ℝ ∞ weightArg x := by unfold weightArg; fun_prop
    have hp' : ContDiffAt ℝ ∞ polarArg x := by unfold polarArg; fun_prop
    have hn := (h.cover _ hu _ hp).1
    have hf := polar_smooth (zero_lt_one.trans_le hb) hr hn.2.2.1 hn.1
    have hs := (weight_time_smooth h.band hw).1.comp x ht
    have hd : ContDiffAt ℝ ∞
        (fun y : Coordinates => 1+shearB e*(y.1.1.1.1*y.2.1.2.1)^2) x := by fun_prop
    have hm := hd.sqrt (show 1+shearB e*(x.1.1.1.1*x.2.1.2.1)^2 ≠ 0 by positivity)
    have ha : ContDiffAt ℝ ∞ (tubeAt e χ) x :=
      hχ.contDiffAt.comp x (hs.sub ((contDiffAt_const (c:=(2:ℝ))).mul hm))
    exact (((hh.smooth.contDiffAt.comp x contDiffAt_snd).mul ha).mul
      ((weight_smooth h.band hw j).comp x ht)).mul (hf.comp x hp')
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    have hn : ∀ᶠ y : Coordinates in 𝓝 x, y.2 ∉ basicBox a b c d ×ˢ gBand :=
      continuous_snd.continuousAt ((hc.prod gBand_closed).isOpen_compl.mem_nhds hx)
    filter_upwards [hn] with y hy
    apply source_zero
    by_cases hp : y.2.1 ∈ basicBox a b c d
    · exact hh.band _ _ (fun hg => hy ⟨hp,hg⟩)
    · exact hh.outside hp _

end Flandrin.OpposingTemporal.Stationary.Low
