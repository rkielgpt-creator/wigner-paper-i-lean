module
public import OpposingOffDecay
public import OpposingLowUniformAngleDot

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {ι : Type} {a b c d r δ μ ε L e : ℝ} {f : ι → Params}
  {H : ι → VAmplitude} {χ : ℝ → ℂ}

def slice (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (s : Params) (z U g W : ℝ) :=
  source e j χ H (Pars s,((W,z,U),g))

theorem source_decay (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*ε ≤ δ) (hs : ε ≤ 1/(8*shearB e))
    (hv : ∀ i, Shell ε L (f i)) (j : ℕ) (hχ : ContDiff ℝ ∞ χ)
    (hh : UniformChartMaskDot a b c d H) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z ∈ Icc (1/2:ℝ) 2, ∀ U ∈ Icc c d, ∀ g ∈ gBand,
    ∀ p ∈ disk (radius (shearB e) d), ∀ D : ℝ, 0 < D →
    ∀ θ : ℝ → ℝ, (∀ w ∈ Icc a b, HasDerivAt θ (D*model (p,w)) w) →
    (∀ w ∈ Icc a b, gap (shearB e) ≤ |model (p,w)|) →
    ‖∫ w in a..b, slice e j χ (H i) (f i) z U g w * wave (θ w)‖ ≤ C/D^N := by
  obtain ⟨hs₁,hs₂⟩ := nonres_uniform_source_control_dot hp hb hd hs hv j hχ hh
  let T := ι × (Icc (1/2:ℝ) 2 × Icc c d) × gBand
  let A (t : T) := slice e j χ (H t.1) (f t.1) t.2.1.1.val t.2.1.2.val t.2.2.val
  have hA (t : T) : ContDiff ℝ ∞ (A t) :=
    (hs₁ t.1).comp (show ContDiff ℝ ∞ (fun w : ℝ => ((w,t.2.1.1.val,t.2.1.2.val),t.2.2.val)) by fun_prop)
  have hg : IsCompact gBand := isCompact_Icc.of_isClosed_subset gBand_closed
    (fun _ hx => abs_le.mp hx.2)
  have hctrl : Control (Icc a b) A := by
    have hu := pair (Control.fixed T (isCompact_Icc (a:=a) (b:=b)) contDiff_id)
      (pair (constant_compact (Icc a b) isCompact_Icc (fun t : T => t.2.1.1.property))
        (constant_compact (Icc a b) isCompact_Icc (fun t : T => t.2.1.2.property)))
    have ht := pair hu (constant_compact (Icc a b) hg (fun t : T => t.2.2.property))
    exact (hs₂.pre (fun t : T => t.1)).comp ht (fun t _ h =>
      ⟨⟨h,t.2.1.1.property,t.2.1.2.property⟩,t.2.2.property⟩)
  have hz (t : T) : ∃ S : Set ℝ, IsClosed S ∧ a ∉ S ∧ b ∉ S ∧ ∀ w ∉ S, A t w = 0 := by
    obtain ⟨P,hP,hI,h0⟩ := hh.space
    let u (w : ℝ) : Physical := (w,t.2.1.1.val,t.2.1.2.val)
    refine ⟨u ⁻¹' P,hP.preimage (by unfold u; fun_prop),fun ha =>
      lt_irrefl a (hI (show u a ∈ P from ha)).1.1,fun hb' =>
      lt_irrefl b (hI (show u b ∈ P from hb')).1.2,?_⟩
    intro w hw
    exact source_zero (x:=(Pars (f t.1),u w,t.2.2.val)) (h0 t.1 (u w) hw _) e j χ
  obtain ⟨C,hC,hout⟩ := model_decay (hp.margin.trans hp.left) hp.input
    (zero_lt_one.trans_le hb.base) hA hctrl hz (radius (shearB e) d) N
  exact ⟨C,hC,fun i z hz U hU g hg' => hout (i,(⟨z,hz⟩,⟨U,hU⟩),⟨g,hg'⟩)⟩

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
