module
public import OpposingLowResonantIntegral

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

def maskBox (a b c d : ℝ) := basicBox a b c d ×ˢ gBand

theorem basic_compact (a b c d : ℝ) : IsCompact (basicBox a b c d) :=
  isCompact_Icc.prod (box.compact _ _ _ _)

theorem mask_compact (a b c d : ℝ) : IsCompact (maskBox a b c d) :=
  (basic_compact _ _ _ _).prod
    ((isCompact_Icc (a:=(-2:ℝ)) (b:=2)).of_isClosed_subset gBand_closed
      (fun _ h => abs_le.mp h.2))

/-- Smooth masks may vary with the shell or other parameters. The
only uniform bounds imposed here are ordinary jets in W,z,U,g on
the compact input box before changing the detuning coordinate. -/
structure MaskFamily (a b c d : ℝ) (J : ι → VAmplitude) : Prop where
  member : ∀ i, ChartMask a b c d (J i)
  control : Control (maskBox a b c d) J

theorem MaskFamily.pre {κ : Type} (hh : MaskFamily a b c d J) (k : κ → ι) :
    MaskFamily a b c d (fun i => J (k i)) :=
  ⟨fun i => hh.member (k i),hh.control.pre k⟩

theorem zero_extension_control {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set E} {F : ι → E → ℂ} (hc : Control S F)
    (hz : ∀ i, ∀ x ∈ T, x ∉ S → F i =ᶠ[𝓝 x] (fun _ => 0)) : Control T F := by
  have he : Control T (fun _ : ι => fun _ => (0:ℂ)) :=
    Control.const T (le_refl 0) (fun _ => by simp)
  constructor
  · intro i x hx
    by_cases hs : x ∈ S
    · exact hc.smooth i x hs
    · exact (he.smooth i x hx).congr_of_eventuallyEq (hz i x hx hs)
  · intro n
    obtain ⟨C,hC,hb⟩ := hc.bounds n
    obtain ⟨D,hD,hd⟩ := he.bounds n
    refine ⟨max C D,le_max_of_le_left hC,?_⟩
    intro i x hx
    by_cases hs : x ∈ S
    · exact le_max_of_le_left (hb i x hs)
    · rw [((hz i x hx hs).iteratedFDeriv ℝ n).eq_of_nhds]
      exact le_max_of_le_right (hd i x hx)

theorem Domain.factor_smooth (h : Domain e a b c d r δ μ δ₀ K V)
    (hχ : ContDiff ℝ ∞ χ) {x : Coordinates}
    (hx : x ∈ arena δ₀ K ×ˢ maskBox a b c d) :
    ContDiffAt ℝ ∞ (tubeAt e χ) x ∧
      ContDiffAt ℝ ∞ (fun y => polarGaussian (shearB e) (polarArg y)) x := by
  obtain ⟨hu,hp,hg⟩ := hx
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
  exact ⟨hχ.contDiffAt.comp x (hs.sub ((contDiffAt_const (c:=(2:ℝ))).mul hm)),hf.comp x hp'⟩

theorem Domain.source_control (h : Domain e a b c d r δ μ δ₀ K V) (j : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : MaskFamily a b c d J) :
    Control (arena δ₀ K ×ˢ (basicBox a b c d ×ˢ (univ : Set ℝ)))
      (fun i => source e j χ (J i)) := by
  have hc := (arena_compact δ₀ K).prod (mask_compact a b c d)
  have hm := hh.control.comp (Control.fixed ι hc contDiff_snd) (fun _ _ hx => hx.2)
  have ht := compact_control ι hc (f:=tubeAt e χ) (fun _ hx => (h.factor_smooth hχ hx).1)
  have hw := compact_control ι hc (f:=fun y => weight e j (weightArg y)) (fun x hx =>
    (weight_smooth h.band (h.args hx.1 hx.2.1 hx.2.2).1 j).comp x
      (show ContDiffAt ℝ ∞ weightArg x by unfold weightArg; fun_prop))
  have hg := compact_control ι hc (f:=fun y => polarGaussian (shearB e) (polarArg y))
    (fun _ hx => (h.factor_smooth hχ hx).2)
  apply zero_extension_control (product (product (product hm ht) hw) hg)
  intro i x hx hn
  have hn' : x.2.2 ∉ gBand := fun h => hn ⟨hx.1,hx.2.1,h⟩
  have h₀ : ∀ᶠ y : Coordinates in 𝓝 x, y.2.2 ∉ gBand :=
    (continuous_snd.comp continuous_snd).continuousAt (gBand_closed.isOpen_compl.mem_nhds hn')
  filter_upwards [h₀] with y hy
  change source e j χ (J i) y = 0
  apply source_zero
  exact (hh.member i).band _ _ hy

end Flandrin.OpposingTemporal.Stationary.Low
