module
public import OpposingLowSource

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

def transformed (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (x : Coordinates) :=
  (detJ (shearB e) (core x) x.2.2 : ℂ) *
    source e j χ H (x.1,x.2.1,detG (shearB e) (core x) x.2.2)

def transAmp (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (s : Params) (x : VPoint) :=
  transformed e j χ H (Pars s,x)

namespace Domain

variable (h : Domain e a b c d r δ μ δ₀ K V)
include h

theorem trans_smooth (j : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    {x : Coordinates} (hu : x.1 ∈ arena δ₀ K) :
    ContDiffAt ℝ ∞ (transformed e j χ H) x := by
  by_cases hp : x.2.1 ∈ basicBox a b c d
  · have hp' : ContDiffAt ℝ ∞ core x := by unfold core; fun_prop
    have hv : ContDiffAt ℝ ∞ (fun y : Coordinates => y.2.2) x := by fun_prop
    obtain ⟨_,hg,hj⟩ := smooth_change hp' hv (zero_lt_one.trans_le h.band.base)
      (h.cover _ hu _ hp).1
    have hm : ContDiffAt ℝ ∞ (fun y : Coordinates =>
        (y.1,y.2.1,detG (shearB e) (core y) y.2.2)) x := by fun_prop
    have hs := h.source_smooth j hχ hh
      (x:=(x.1,x.2.1,detG (shearB e) (core x) x.2.2)) hu
    have hf := hs.comp (f:=fun y : Coordinates => (y.1,y.2.1,detG (shearB e) (core y) y.2.2)) x hm
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hj).mul hf
  · have hc : IsClosed (basicBox a b c d) :=
      isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    have hn : ∀ᶠ y : Coordinates in 𝓝 x, y.2.1 ∉ basicBox a b c d :=
      (continuous_fst.comp continuous_snd).continuousAt (hc.isOpen_compl.mem_nhds hp)
    filter_upwards [hn] with y hy
    unfold transformed
    apply mul_eq_zero_of_right
    apply source_zero
    exact hh.outside hy _

theorem localized (j : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    {f : ι → Params} (hv : ∀ i, Pars (f i) ∈ arena δ₀ K) :
    Localized a b c d V (fun i => transAmp e j χ H (f i)) := by
  have hs : IsCompact (basicBox a b c d) := isCompact_Icc.prod (box.compact _ _ _ _)
  refine ⟨?_,sections (f:=transformed e j χ H) (v:=fun i => Pars (f i))
    (hs.prod isCompact_uIcc) (arena_compact _ _) (fun _ hx => h.trans_smooth j hχ hh hx.1) hv,?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hc := h.trans_smooth j hχ hh (x:=(Pars (f i),x)) (hv i)
    exact hc.comp x (show ContDiffAt ℝ ∞ (fun y : VPoint => (Pars (f i),y)) x by fun_prop)
  · intro i
    obtain ⟨S,hS,hi,hz⟩ := hh.space
    refine ⟨S,hS,hi,?_⟩
    intro p hp v _
    unfold transAmp transformed
    exact mul_eq_zero_of_right _ (source_zero (hz p hp _) _ _ _)

end Domain

end Flandrin.OpposingTemporal.Stationary.Low
