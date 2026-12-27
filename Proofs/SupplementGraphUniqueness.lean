module
public import SupplementGraphDirections

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
abbrev Params (d : ℕ) := Fin d → ℂ

def EntireForm (F : Params d → Params d → ℂ) : Prop :=
  ∀ a b c e, Differentiable ℂ (fun z : ℂ => F (a+z • b) (c+conj z • e))

theorem line_unique {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ r : ℝ, f r = g r) (z : ℂ) : f z = g z := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using hr
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun x _ => hf.analyticAt x) (fun x _ => hg.analyticAt x) isPreconnected_univ
    (Set.mem_univ 0) (ht.frequently (Eventually.of_forall h).frequently) (Set.mem_univ z)

theorem param_real (x : Phase d) (t : ℝ) : param (t • x) = (t:ℂ) • param x := by
  funext i
  simp [param,classicalParam]
  ring

theorem diagram_eq {F G : Params d → Params d → ℂ} (hf : EntireForm F) (hg : EntireForm G)
    {M : Mat d} (hm : M ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (h : ∀ s, F (param s) (param (M *ᵥ s)) = G (param s) (param (M *ᵥ s))) (z w : Params d) :
    F z w = G z w := by
  obtain ⟨⟨s,t⟩,hst⟩ := directions_surj hm (unparam z,unparam w)
  change (s-paperJ d *ᵥ t,M *ᵥ s + paperJ d *ᵥ M *ᵥ t) = _ at hst
  obtain ⟨hs,hw⟩ := Prod.mk.inj hst
  have hz := congrArg param hs
  have hy := congrArg param hw
  rw [sub_eq_add_neg,param_add,←neg_one_smul ℝ (paperJ d *ᵥ t),
    param_real,param_turn,ofReal_neg,ofReal_one,smul_smul,neg_mul_neg,one_mul,param_unparam] at hz
  rw [param_add,param_turn,param_unparam] at hy
  have he := line_unique (hf (param s) (param t) (param (M *ᵥ s)) (param (M *ᵥ t)))
    (hg (param s) (param t) (param (M *ᵥ s)) (param (M *ᵥ t))) (fun r => by
      have hr := h (s+r • t)
      rw [Matrix.mulVec_add,Matrix.mulVec_smul,param_add,param_add,param_real,param_real] at hr
      rw [conj_ofReal]
      exact hr) I
  rwa [conj_I,hz,hy] at he

#print axioms diagram_eq
end Flandrin.Graph
